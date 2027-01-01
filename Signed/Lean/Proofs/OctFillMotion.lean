import OctFillDegree

/-! An infinitesimal block deformation. Velocities are assigned to the
old marks. Joint compatibility is imposed only on the six sites. -/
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


namespace Motion

/-- All sufficiently small positive parameters. -/
def Tiny (P : ℝ → Prop) : Prop := ∃ d : ℝ, 0<d ∧ ∀ e : ℝ, 0<e → e<d → P e

variable {M R : ℝ→Prop}

theorem always (h : ∀ e>0, M e) : Tiny M :=
  ⟨1,one_pos,fun e he _ => h e he⟩

theorem Tiny.and (h : Tiny M) (k : Tiny R) : Tiny (fun e => M e ∧ R e) := by
  obtain ⟨d,hd,one⟩ := h
  obtain ⟨b,hb,two⟩ := k
  exact ⟨_,lt_min hd hb,fun e he small => ⟨one e he (lt_min_iff.mp small).1,two e he (lt_min_iff.mp small).2⟩⟩

theorem Tiny.imp (h : Tiny M) (push : ∀ e, 0<e → M e → R e) : Tiny R := by
  obtain ⟨d,hd,one⟩ := h
  exact ⟨d,hd,fun e he small => push e he (one e he small)⟩

theorem gather {α : Type} (C : Finset α) (p : α → ℝ → Prop) (each : ∀ i∈C, Tiny (p i)) :
    Tiny (fun e => ∀ i∈C, p i e) := by
  induction C using Finset.induction_on with
  | empty => apply always;simp
  | @insert i S fresh ih =>
    have fix := (each _ (mem_insert_self i S)).and (ih (fun j hj => each _ (mem_insert_of_mem hj)))
    exact fix.imp (by intro e _ step;rw [forall_mem_insert];exact step)

theorem affine {a b c d : ℝ} (sep : a<b) : Tiny (fun e => a+e*c < b+e*d) := by
  refine ⟨(b-a)/(|c-d|+1),div_pos (sub_pos.mpr sep) (by positivity),?_⟩
  intro e he tiny
  have step := (lt_div_iff₀ (by positivity : 0 < |c-d|+1)).mp tiny
  linarith only [step,mul_le_mul_of_nonneg_left (le_abs_self (c-d)) he.le,he]

structure Velocity where
  delta : Plane → V
  rate : Block → ℝ

variable (h : Velocity)

def move (e : ℝ) (x : Plane) : Plane := ⟨x.pt + e • h.delta x⟩
def driftBlock (e : ℝ) (a : Block) : Block :=
  ⟨a.base + e • h.delta (a.place p₀),max (a.scale/2) (a.scale + e*h.rate a),
    (half_pos a.pos).trans_le (le_max_left ..),a.orient,a.symmetry⟩

def Anchored (P : List Block) :=
  ∀ a∈P, ∀ i∈Model.six, h.delta (a.place i) = h.delta (a.place p₀)+h.rate a • a.orient i.pt

def linear (e : ℝ) (a : Block) := (driftBlock h e a).scale=a.scale+e*h.rate a

theorem linear_steps (a : Block) : Tiny (fun e => linear h e a) := by
  let data := affine (c:=0) (d:=h.rate a) (show a.scale/2 < a.scale by linarith [a.pos])
  apply data.imp
  intro e _ bound
  simp only [mul_zero,add_zero] at bound
  exact max_eq_right bound.le

theorem offset (act : linear h k a) (i : Plane) :
    ((driftBlock h k a).place i).pt=(a.place i).pt +
      k • (h.delta (a.place p₀)+h.rate a • a.orient i.pt) := by
  change (driftBlock h k a).base+(driftBlock h k a).scale • a.orient i.pt = _
  rw [act]
  change (a.base+k • h.delta (a.place p₀))+(a.scale+k*h.rate a) • a.orient i.pt =
      a.base+a.scale • a.orient i.pt+k • (h.delta (a.place p₀)+h.rate a • a.orient i.pt)
  module

theorem aligned {h : Velocity} (lock : Anchored h P) (act : linear h k a)
    (mem : a∈P) (i : Plane) (mi : i∈Model.six) :
    (driftBlock h k a).place i=move h k (a.place i) := by
  apply Plane.ext
  rw [offset _ act]
  simp only [move,lock a mem _ mi]

theorem membership {h : Velocity} (lock : Anchored h P) (act : linear h k a)
    (mem : a∈P) : (driftBlock h k a).sites = a.sites.image (move h k) := by
  rw [Block.sites,Block.sites,image_image,← check_terminals]
  exact image_congr (fun i mi => aligned lock act mem i mi)

theorem close (hd : 0<D) (v : V) : Tiny (fun e => |e| * N v ≤ D) := by
  apply (affine (c:=N v) (d:=0) hd).imp
  intro e he old
  rw [abs_of_pos he];linarith only [old]

theorem on_mark (hd : 0<D) (x : Plane) : Tiny (fun e => dist x (move h e x)≤D) := by
  apply (close hd (h.delta x)).imp
  intro e _ ok
  rw [dist_comm,Plane.dist_def,show (move h e x).pt-x.pt=e • h.delta x from add_sub_cancel_left ..,N_smul]
  exact ok

def NearOne (D : ℝ) (a : Block) (e : ℝ) :=
  Within (part a) (part (driftBlock h e a)) D ∧ Within (part (driftBlock h e a)) (part a) D

theorem on_tile (hd : 0<D) (a : Block) : Tiny (NearOne h D a) := by
  let U : Finset Plane := Model.six ∪ {J₀,J₁,J₂,J₃}
  have test : Tiny (fun e => ∀ i∈U, |e| * N (h.delta (a.place p₀)+h.rate a • a.orient i.pt)≤D) :=
    gather U _ (fun i _ => close hd _)
  apply ((linear_steps h a).and test).imp
  rintro e _ ⟨step,cost⟩
  have good (x : Plane) (mem : x∈Model.six ∨ x∈({J₀,J₁,J₂,J₃} : Finset Plane)) :
      dist (a.place x) ((driftBlock h e a).place x) ≤ D := by
    rw [dist_comm,Plane.dist_def,offset h step,add_sub_cancel_left,N_smul]
    exact cost _ (mem_union.mpr mem)
  exact ⟨(drift_near _ _ good).2,(drift_near _ _ (fun x hx => by rw [dist_comm];exact good x hx)).2⟩

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.on_tile
