import OctFillPair
import OctExampleTube

/-! A pendant block may be shortened at a joint without disturbing the
drawing on the other side. Tight cross-distances are the only constraints
to check. -/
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


open Metric
def trim (a : Block) (l : ℝ) (h : l < a.scale) : Block :=
  ⟨a.base,a.scale-l,sub_pos.mpr h,a.orient,a.symmetry⟩

variable (a : Block) {e : ℝ} (he : e < a.scale)

theorem pivot : (trim a e he).place p₀ = a.place p₀ := by
  apply Plane.ext
  simp [Block.place,p₀,trim,a.symmetry.zero_eq]

theorem shift (x : Plane) :
    ((trim a e he).place x).pt = (a.place x).pt - e • a.orient x.pt := by
  simp only [Block.place,trim,sub_smul,add_sub_assoc]

theorem drift (x : Plane) : dist (a.place x) ((trim a e he).place x) = |e| *N x.pt := by
  rw [Plane.dist_def,shift,sub_sub_cancel,N_smul,a.symmetry.norm]

variable {a}

def Within (X Y : Set Plane) (D : ℝ) := ∀ x ∈ X, ∃ y∈Y, dist x y ≤ D

theorem drift_near  (a b : Block) (small : ∀ x, x ∈ Model.six ∨ x ∈ ({J₀,J₁,J₂,J₃} : Finset Plane) →
    dist (a.place x) (b.place x) ≤ D) :
    Within (↑a.sites) (↑b.sites) D ∧ Within (part a) (part b) D := by
  constructor
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rw [← check_terminals] at hv
    exact ⟨_,site b hv,small v (.inl hv)⟩
  rintro _ ⟨_,arm,⟨f,⟨lo,hi⟩,rfl⟩⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp arm
  rw [← check_arms] at hv
  have bound : (v.1 ∈ Model.six ∨ v.1 ∈ ({J₀,J₁,J₂,J₃} : Finset Plane)) ∧ (v.2 ∈ Model.six ∨ v.2 ∈ ({J₀,J₁,J₂,J₃} : Finset Plane)) := by
    simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Model.six]
  exact ⟨_,⟨_,List.mem_map.mpr ⟨v,show v ∈ Six.rods by rw [← check_arms];exact hv,rfl⟩,f,⟨lo,hi⟩,rfl⟩,
    Example.convex_pair _ _ _ _ (small v.1 bound.1) (small v.2 bound.2) lo hi⟩

theorem bounded_model : ∃ R : ℝ, 0<R ∧ ∀ x, x∈Model.six ∨ x∈({J₀,J₁,J₂,J₃} : Finset Plane) → N x.pt ≤ R := by
  let U : Finset Plane := Model.six ∪ {J₀,J₁,J₂,J₃}
  obtain ⟨p,_,h⟩ := U.exists_max_image (fun z => N z.pt) ⟨p₀,by simp [U,Model.six]⟩
  exact ⟨N p.pt+1,by linarith [N_nonneg p.pt],fun x hx =>
    le_trans (h x (mem_union.mpr hx)) (by linarith)⟩

def Approx (s : Finset Plane) (P : List Block) (m : ℕ) :=
  ∀ D : ℝ, 0<D → ∃ t B Q, Layout t B Q ∧ Q.length=m ∧
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ D ∧ hausdorffDist (ink P) (ink Q) ≤ D

theorem approx_of_fill {m : ℕ} (h : Fillable s P m) : Approx s P m := by
  intro D hd
  obtain ⟨u,K,R,lay,len,pad⟩ := h D hd
  exact ⟨_,_,_,lay,len,pad.site_error hd,pad.drawing_error hd⟩

theorem approx_limit {m : ℕ} (p : Layout s A P) (slots : P.length ≤ m)
    (release : ∀ D : ℝ, 0<D → ∃ t B Q, Layout t B Q ∧ Q.length=P.length ∧ Outlet t ∧
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ D ∧ hausdorffDist (ink P) (ink Q) ≤ D) :
    Approx s P m := by
  intro D hd
  obtain ⟨u,K,R,h,sz,hole,sm,im⟩ := release (D/2) (half_pos hd)
  obtain ⟨w,L,T,q,len,ok⟩ := fill_to h hole (half_pos hd) (show R.length≤m from sz.trans_le slots)
  refine ⟨_,_,_,q,len,?_,?_⟩
  · have alive : (↑u : Set Plane).Nonempty := coe_nonempty.mpr (card_pos.mp (by have := Images.two h;omega))
    have pos : (↑s : Set Plane).Nonempty := coe_nonempty.mpr (card_pos.mp (by have := Images.two p;omega))
    have lim := hausdorffEDist_ne_top_of_nonempty_of_bounded pos alive s.finite_toSet.isBounded u.finite_toSet.isBounded
    exact (hausdorffDist_triangle (u:=(↑w:Set Plane)) lim).trans
      ((add_le_add sm (ok.site_error (half_pos hd))).trans (by linarith))
  have lim := hausdorffEDist_ne_top_of_nonempty_of_bounded (compact p).2.1.nonempty
    (compact h).2.1.nonempty (compact p).1.isBounded (compact h).1.isBounded
  exact (hausdorffDist_triangle (u:=ink T) lim).trans
    ((add_le_add im (ok.drawing_error (half_pos hd))).trans (by linarith))

end Oct.Fill
#print axioms Oct.Fill.drift_near
#print axioms Oct.Fill.approx_limit
