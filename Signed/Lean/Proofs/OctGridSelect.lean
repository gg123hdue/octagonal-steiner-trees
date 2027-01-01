import OctGridCells

/-! The cell cover of a connected picture has one ordinary-neighbour
component. A diagonal step factors through another cell at the same point. -/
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


variable {X : Set Plane}

def Active (X : Set Plane) (i : Grid) := ∃ x ∈ X, x ∈ cell i

theorem cross_cell (x : Plane) (a : x ∈ cell i) (b : x ∈ cell j) :
    i=j ∨ Adj i j ∨ (x ∈ cell (i.1,j.2) ∧ Adj i (i.1,j.2) ∧ Adj (i.1,j.2) j) := by
  have along {e : ℝ} {s t : ℤ} (hx : |e-s|<1) (hy : |e-t|<1) :
      s≤t+1 ∧ t≤s+1 := by
    have near : (s:ℝ) < t+2 ∧ (t:ℝ) < s+2 := by
      rw [abs_lt] at hx hy;constructor <;> linarith
    have limit : s < t+2 ∧ t<s+2 := by exact_mod_cast near
    omega
  have k := along (s:=i.1) (t:=j.1) (e:=axis x) a.1 b.1
  have m := along (s:=i.2) (t:=j.2) (e:=other x) a.2 b.2
  by_cases direct : i=j ∨ Adj i j
  · exact direct.imp_right .inl
  refine .inr (.inr ⟨⟨a.1,b.2⟩,?_⟩)
  simp only [Adj,Prod.ext_iff] at direct ⊢
  grind

def cloud (C : Finset Grid) := ⋃ i ∈ C, cell i

theorem in_cloud {x : Plane} : x ∈ cloud C ↔ ∃ i ∈ C, x ∈ cell i := by
  simp [cloud]

theorem cloud_open (C : Finset Grid) : IsOpen (cloud C) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => cell_open _

theorem cell_net (connected : IsConnected X) (hU : ∀ i, i ∈ U ↔ Active X i) :
    ∃ C : Finset Grid, ∃ S P, Patch C S P ∧ C ⊆ U ∧ X ⊆ cloud C := by
  obtain ⟨x,mx⟩ := connected.nonempty
  obtain ⟨b,hb⟩ := cell_exists x
  obtain ⟨C,S,P,m,mb,cu,closed⟩ := spanning U b ((hU _).mpr ⟨x,mx,hb⟩)
  refine ⟨C,S,P,m,cu,?_⟩
  have all : X ⊆ cloud C ∪ cloud (U \ C) := by
    intro z hz
    obtain ⟨i,mi⟩ := cell_exists z
    by_cases active : i ∈ C
    · exact .inl (in_cloud.mpr ⟨_,active,mi⟩)
    exact .inr (in_cloud.mpr ⟨i,mem_sdiff.mpr ⟨(hU _).mpr ⟨_,hz,mi⟩,active⟩,mi⟩)
  intro z hz
  by_contra fail
  obtain ⟨w,mw,left,right⟩ := connected.isPreconnected _ _ (cloud_open C) (cloud_open (U \ C))
    all ⟨_,mx,in_cloud.mpr ⟨_,mb,hb⟩⟩ ⟨_,hz,(all hz).resolve_left fail⟩
  obtain ⟨i,mi,hi⟩ := in_cloud.mp left
  obtain ⟨j,mj,hj⟩ := in_cloud.mp right
  obtain ⟨u,r⟩ := mem_sdiff.mp mj
  rcases cross_cell _ hi hj with rfl|link|⟨g,a,b⟩
  · exact r mi
  · exact r (closed _ mi j u link)
  exact r (closed _ (closed _ mi _ ((hU _).mpr ⟨_,mw,g⟩) a) j u b)

def square (s : ℝ) := Finset.Icc (⌊s⌋-1) (⌊s⌋+2)
def window (x : Plane) := square (axis x) ×ˢ square (other x)

theorem window_card (x : Plane) : (window x).card ≤ 16 := by
  rw [window,card_product,square,square,Int.card_Icc,Int.card_Icc]
  have val (n : ℤ) : (n+2+1-(n-1)).toNat = 4 := by omega
  rw [val,val]

theorem window_hit (hit : x ∈ cell i) (d : dist x y ≤ 1) : i ∈ window y := by
  have into (a b : ℝ) (j : ℤ) (close : |a-j|<1) (step : |a-b| ≤ dist x y) : j ∈ square b := by
    rw [abs_lt] at close
    rw [abs_le] at step
    have box : ((⌊b⌋:ℤ):ℝ)-2 < (j:ℝ) ∧ (j:ℝ) < (⌊b⌋:ℤ)+3 := by
      constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b]
    have h : ⌊b⌋-2 < j ∧ j<⌊b⌋+3 := by exact_mod_cast box
    rw [square,mem_Icc];omega
  exact mem_product.mpr ⟨into _ _ _ hit.1 (axis_lip x y),into _ _ _ hit.2 (other_lip x y)⟩

theorem select_area (connected : IsConnected X) {L : Finset Grid}
    (sub : ∀ i, Active X i → i ∈ L) :
    ∃ C : Finset Grid, ∃ S P, Patch C S P ∧ C.card ≤ L.card ∧
      (∀ i ∈ C, Active X i) ∧ X ⊆ cloud C := by
  classical
  let U := L.filter (Active X)
  have spec (i : Grid) : i ∈ U ↔ Active X i :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub _ h,h⟩⟩
  obtain ⟨C,S,P,box,small,reach⟩ := cell_net connected spec
  exact ⟨_,_,_,box,card_le_card (small.trans (filter_subset _ _)),fun _ hi => (spec _).mp (small hi),reach⟩

end Oct.GridProof
#print axioms Oct.GridProof.select_area
