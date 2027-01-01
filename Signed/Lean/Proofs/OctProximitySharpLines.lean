import OctProximitySharpAnchor

/-! Four sample parameters give three line certificates, each with
a fixed transverse error at the common anchor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D m : ℝ} {i j h : V}

theorem Cone.here (u : Cone P x d) : ∃ a ∈ P, ∃ l, 0 < l ∧ Link a x (go x d l) := by
  obtain ⟨_,l,p,a,m,u⟩ := u
  exact ⟨_,m,l,p,u⟩

theorem Cone.compass (u : Cone P x d) : Compass d := by
  obtain ⟨n,l,p,a⟩ := u;exact compass_shot a n p

theorem Cone.same (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (c : Cone P x h) : h=d ∨ h=f ∨ h=g := by
  obtain ⟨b,mb,l,hl,edge⟩ := c.here
  obtain rfl := v.point.unique p ma v.base mb edge.here
  rcases v.cover _ edge with u|u|u
  · exact .inl (go_unique c.1 v.geom.nd hl (half_pos a.pos) u).1
  · exact .inr (.inl (go_unique c.1 v.geom.nf hl (long_pos a.pos) u).1)
  exact .inr (.inr (go_unique c.1 v.geom.ng hl v.pos u).1)

theorem Cone.joint (p : Layout s A P) (u : Cone P x d) (v : Cone P x f) (w : Cone P x g)
    (df : d ≠ f) (dg : d ≠ g) (fg : f ≠ g) : Hub P x := by
  obtain ⟨a,ma,i,hi,e⟩ := u.here
  obtain ⟨b,mb,j,hj,o⟩ := v.here
  obtain ⟨c,mc,n,hn,r⟩ := w.here
  rcases edges_at e with z|⟨z,_,_⟩
  · exact ⟨_,ma,z⟩
  rcases edges_at o with t|⟨t,_,_⟩
  · exact ⟨_,mb,t⟩
  rcases edges_at r with z'|⟨z',_,_⟩
  · exact ⟨_,mc,z'⟩
  rcases p.incidence.no_three ma mb mc z t z' with rfl|rfl|rfl
  · exact (df (go_unique u.1 v.1 hi hj (only_tip z e o)).1).elim
  · exact (dg (go_unique u.1 w.1 hi hn (only_tip z e r)).1).elim
  exact (fg (go_unique v.1 w.1 hj hn (only_tip t o r)).1).elim

theorem Cone.limited (p : Layout s A P) (u : Cone P x d) (v : Cone P x f) (w : Cone P x g)
    (e : Cone P x h) : d=f ∨ d=g ∨ d=h ∨ f=g ∨ f=h ∨ g=h := by
  by_cases test : d=f ∨ d=g ∨ f=g
  · tauto
  push Not at test
  obtain ⟨a,ma,hub⟩ := u.joint p v w test.1 test.2.1 test.2.2
  obtain ⟨_,_,_,_,j⟩ := hub.frame
  have a1 := u.same p ma j
  have a2 := v.same p ma j
  have a3 := w.same p ma j
  have a4 := e.same p ma j
  grind

def Parallel (P : List Block) (x y : Plane) (d : V) (D : ℝ) :=
  (Cone P y d ∨ Cone P y (-d)) ∧ ∃ m : ℝ, N (x.pt-y.pt + m • d) ≤ D

theorem line_hit (q : Layout t B Q) (hd : 0<D) (pq : Near P Q D) (large : Room Q D)
    (ma : a ∈ P) (big : 80*D ≤ a.scale) (v : Frame a x d f g k)
    (vy : Vertex Q y) (close : dist x y ≤ 8*D) {h : V} (pick : h=d ∨ h=f ∨ h=g) :
    Parallel Q x y h D := by
  have member {i : ℝ} (l : 0 ≤ i) (u : i ≤ 10*D) :=
    sample q hd pq large ma big v vy close pick l u
  obtain ⟨a0,v0,e0,_,h0⟩ := member (le_refl 0) (by linarith)
  obtain ⟨a1,v1,e1,_,h1⟩ := member (show 0 ≤ 13/4*D by linarith) (by linarith)
  obtain ⟨a2,v2,e2,_,h2⟩ := member (show 0 ≤ 26/4*D by linarith) (by linarith)
  obtain ⟨a3,v3,e3,_,h3⟩ := member (show 0 ≤ 39/4*D by linarith) (by linarith)
  have ih := (frame_compass ma v pick).1
  have used {i j r t : ℝ} {b c : V} (e : b = c) (w : Cone Q y b)
      (m : dist (go x h i) (go y b r) ≤ D)
      (n : dist (go x h j) (go y c t) ≤ D)
      (le : 3*D < j-i) : Parallel Q x y h D := by
    subst c
    rcases line_pair ih w.compass hd m n le with e|e
    · subst b;exact ⟨.inl w,i-r,by rw [← gap_go];exact m⟩
    have op : b= -h := by rw [e,neg_neg]
    rw [op] at m w
    rw [show go y (-h) r = go y h (-r) by simp [go]] at m
    exact ⟨.inr w,i-(-r),by rw [← gap_go];exact m⟩
  rcases v0.limited q v1 v2 v3 with same|same|same|same|same|same
  · exact used same v0 h0 h1 (by linarith)
  · exact used same v0 h0 h2 (by linarith)
  · exact used same v0 h0 h3 (by linarith)
  · exact used same v1 h1 h2 (by linarith)
  · exact used same v1 h1 h3 (by linarith)
  exact used same v2 h2 h3 (by linarith)

end Oct.Proximity
#print axioms Oct.Proximity.line_hit
