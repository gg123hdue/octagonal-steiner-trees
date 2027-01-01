import OctFillLoopCode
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def pts (P : List Tile) := P.flatMap Tile.marks

def farther (z x y : Pair) : Bool :=
  decide (x=z) || decide (y=z) || above (sint 16) (x-y)

def passes (a : Tile) (l : List Tile) : Bool :=
  decide (a.face<8) && (if l.isEmpty then true else
    decide (a.point 5 ∈ pts l) && a.marks.all fun x => (pts l).all (farther (a.point 5) x))

def check : List Tile → Bool
  | [] => false
  | a::l => passes a l && (if l.isEmpty then true else check l)

theorem dist_bound {x y : Pair} (good : above (sint 16) (x-y)) : 1 ≤ dist (point16 x) (point16 y) := by
  have h := above_sound good
  rw [val_int] at h
  rw [gap16]
  norm_num at h
  linarith only [h]

def Draw (l : List Tile) : Prop :=
  ∃ s A, Layout s A (l.map Tile.block) ∧
     (∀ x, x ∈ s ↔ ∃ v ∈ pts l, x=point16 v) ∧ ∀ x∈s, ∀ y∈s, A x y ≤ 1

theorem sound {l : List Tile} (ok : check l) : Draw l := by
  induction l with
  | nil => simp [check] at ok
  | cons a l ih =>
    rw [check,Bool.and_eq_true] at ok
    have valid := ok.1
    rw [passes,Bool.and_eq_true,decide_eq_true_eq] at valid
    have lt := valid.1
    have short (x y : Plane) : a.block.threshold x y ≤ 1 := by
      unfold Block.threshold
      split
      · exact zero_le_one
      exact le_rfl
    by_cases emp : l=[]
    · subst l
      exact ⟨_,_,Layout.one _,by simpa [pts] using a.mark_ok lt,fun _ _ _ _ => short ..⟩
    have alive : l.isEmpty=false := by simp [emp]
    obtain ⟨ts,B,g,marks,small⟩ := ih (by simpa [alive] using ok.2)
    have link := valid.2
    rw [alive,ite_eq_right (by decide : false≠true),Bool.and_eq_true,decide_eq_true_eq] at link
    let w := point16 (a.point 5)
    have start : w∈a.block.sites := (a.mark_ok lt _).mpr
      ⟨_,List.mem_map.mpr ⟨5,by simp [tips],rfl⟩,rfl⟩
    have finish : w∈ts := (marks _).mpr ⟨_,link.1,rfl⟩
    have cross (x : Plane) (hx : x∈a.block.sites) (y : Plane) (hy : y∈ts) (nx : x≠w) (ny : y≠w) :
        1≤dist x y := by
      obtain ⟨v,hv,rfl⟩ := (a.mark_ok lt _).mp hx
      obtain ⟨u,hu,rfl⟩ := (marks _).mp hy
      have pair := List.all_eq_true.mp (List.all_eq_true.mp link.2 v hv) u hu
      simp only [farther,Bool.or_eq_true,decide_eq_true_eq] at pair
      rcases pair with (left|right)|good
      · exact (nx (congrArg point16 left)).elim
      · exact (ny (congrArg point16 right)).elim
      exact dist_bound good
    have meet : a.block.sites∩ts={w} := by
      ext z
      rw [mem_inter,mem_singleton]
      refine ⟨?_,by rintro rfl;exact ⟨start,finish⟩⟩
      rintro ⟨u,v⟩
      by_contra bad
      have ee := cross _ u _ v bad bad
      rw [dist_self] at ee
      exact one_pos.not_ge ee
    let j : Divide (a.block.sites∪ts) a.block.sites ts w :=
      ⟨rfl,meet,by rw [a.block.card];decide,Images.two g⟩
    have est (x : Plane) (hx : x∈a.block.sites) (y : Plane) (hy : y∈ts) :
        max (a.block.threshold x w) (B w y) ≤ dist x y := by
      by_cases nx : x=w
      · subst x
        rw [← a.block.level_eq _ start _ start,← g.tracks _ finish _ hy,(ultra _).self]
        exact max_le dist_nonneg (under finish hy)
      by_cases ny : y=w
      · subst y
        rw [← g.tracks _ finish _ finish,← a.block.level_eq _ hx _ start,(ultra _).self]
        exact max_le (under hx start) dist_nonneg
      exact (max_le (short ..) (small _ finish _ hy)).trans (cross _ hx _ hy nx ny)
    refine ⟨_,_,Layout.join j (Layout.one _) g est,?_,?_⟩
    · intro x
      rw [mem_union,a.mark_ok lt,marks]
      simp only [pts,List.flatMap_cons,List.mem_append,or_and_right,exists_or]
    intro x hx y hy
    unfold Assembly.fuse
    split
    next h =>
      split
      · exact short ..
      exact max_le (short ..) (small _ finish _ ((mem_union.mp hy).resolve_left (by assumption)))
    next h =>
      have f := (mem_union.mp hx).resolve_left h
      split
      · exact max_le (small _ f _ finish) (short ..)
      exact small _ f _ ((mem_union.mp hy).resolve_left (by assumption))
end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.sound
