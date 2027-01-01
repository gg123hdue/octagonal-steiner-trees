import OctNearEnd
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

/-- Forcing a terminal match only needs the frame at one end
of the closest original rod. -/
theorem paired_edge (p : Layout s A P) (mb : b ∈ P) (hz : z ∈ s)
    (h : hub b y) (e : Link b y (go y d m)) (nd : N d=1)
    (hl : 0 < l) (hm : 0 < m) (base : dist x y ≤ 128*S)
    (span : |l-m| ≤ 512*S) (big : 16384*S < b.scale) (hs : 0 ≤ S)
    (hit : w ∈ Plane.chords.join x (go x d l)) (close : dist w z ≤ S) :
    go y d m ∈ b.sites ∧ dist (go x d l) z ≤ 4096*S := by
  obtain ⟨i,hi,le,rfl⟩ := inside_ray hit hl
  have tiny : |i-min i m| ≤ 256*(2*S) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total i m with h'|h'
    · rw [min_eq_left h']; linarith
    rw [min_eq_right h']; linarith only [le,(abs_le.mp span).2]
  have both : dist x y ≤ 128*(2*S) := by linarith
  have near := move_tip nd both tiny
  have cut : dist (go y d (min i m)) z ≤ 769*S := by
    linarith only [near,close,dist_triangle_left (go y d (min i m)) z (go x d i)]
  obtain ⟨mark,dist'⟩ := near_site p mb h hz e nd hm (le_min hi hm.le) (min_le_right _ _) cut
    (by linarith)
  have border := move_tip nd both (k:=m) (l:=l) (by linarith only [span])
  exact ⟨mark,by linarith only [dist',border,hs,dist_triangle (go x d l) (go y d m) z]⟩

def Matches (P Q : List Block) (S : ℝ) : Prop :=
  ∀ {a : Block} {x : Plane} {d f g : V} {k : ℝ}, a ∈ P → Frame a x d f g k →
    1073741824*S < a.scale →
    ∃ y, dist x y ≤ 128*S ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∧
      |a.scale-b.scale| ≤ 512*S ∧ |k-m| ≤ 256*S ∧
      (go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites)

theorem part_frame (hw : w ∈ part a) :
    ∃ x d f g k, Frame a x d f g k ∧
      (w ∈ Plane.chords.join x (go x d (a.scale/2)) ∨
       w ∈ Plane.chords.join x (go x f (long a.scale)) ∨
       w ∈ Plane.chords.join x (go x g k)) := by
  obtain ⟨j,mj,e⟩ := hw
  have h : hub a j.2 := by
    have v := model_edges mj
    unfold hub; grind
  obtain ⟨d,f,g,k,fr⟩ := h.frame
  refine ⟨_,_,_,_,_,fr,?_⟩
  have inc := reverse e
  rcases fr.cover j.1 (.inr mj) with eq|eq|eq <;> rw [eq] at inc <;> tauto

theorem long_diff (span : |a.scale-b.scale| ≤ 512*S) :
    |long a.scale-long b.scale| ≤ 512*S := by
  rw [long,long,← sub_mul,abs_mul,abs_of_nonneg (by linarith [r_lo] : (0:ℝ) ≤ (1+r)/4)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [r_hi])).trans span

theorem big_part (q : Layout t B Q) (h : Matches P Q S) (hs : 0 ≤ S)
    (ma : a ∈ P) (big : 1073741824*S < a.scale)
    (hw : w ∈ part a) (hz : z ∈ t) (close : dist w z ≤ S) :
    ∃ z' ∈ a.sites, dist z' z ≤ 4096*S := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hw
  obtain ⟨y,base,b,mb,m,v',span,tip,flags⟩ := h ma v big
  have wide : 16384*S < b.scale := by linarith only [hs,big,(abs_le.mp span).2]
  rcases hit with onD|onF|onG
  · have small : |a.scale/2-b.scale/2| ≤ 512*S := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp span).1,(abs_le.mp span).2]
    obtain ⟨j,j'⟩ := paired_edge q mb hz v'.point v'.axis v.geom.nd
      (half_pos a.pos) (half_pos b.pos) base small wide hs onD close
    exact ⟨_,flags.mpr j,j'⟩
  · obtain ⟨j,_⟩ := paired_edge q mb hz v'.point v'.rail v.geom.nf
      (long_pos a.pos) (long_pos b.pos) base (long_diff span) wide hs onF close
    exact ((v'.rail_hub mb).not_site q (q.tree.cover.member mb j)).elim
  obtain ⟨_,j⟩ := paired_edge q mb hz v'.point (.inr v'.arm) v.geom.ng
    v.pos v'.pos base (by linarith only [hs,tip]) wide hs onG close
  exact ⟨_,v.tip.mark,j⟩

end Oct.NearBlocks
#print axioms Oct.NearBlocks.big_part
