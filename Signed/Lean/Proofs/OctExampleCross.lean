import OctExampleModel

/-! Local certificates for the path inequalities. A record carries one
upper bound on the bottleneck from its site to any site of the core. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}

open scoped Classical

def prefer (v : Alg) : Bool := decide (0 ≤ 1000000*v.1+1414213*v.2)
def top (u v : Alg) : Alg := if prefer (v-u) then v else u
def checkTop (u v : Alg) := between u (top u v) && between v (top u v)
theorem top_sound (u v : Alg) (p : checkTop u v) : max (amount u) (amount v) ≤ amount (top u v) := by
  unfold checkTop at p
  simp only [Bool.and_eq_true] at p
  obtain ⟨l,r⟩ := p
  exact max_le (mul_le_mul_of_nonneg_left (between_sound l) unit_pos.le)
    (mul_le_mul_of_nonneg_left (between_sound r) unit_pos.le)

structure Charge where
  site : Pair
  level : Alg

def toll (x : Charge) := amount x.level

def Row (s : Finset Plane) (A : Assembly.Matrix) (core : Finset Plane) (L : List Charge) :=
  ∀ x ∈ s, ∃ i ∈ L, x=decode i.site ∧ ∀ z ∈ core, A x z ≤ toll i

def clears (joint : Pair) (a b : Charge) :=
  decide (a.site=joint) || decide (b.site=joint) ||
    (between price a.level && checkTop a.level b.level && above (top a.level b.level) (a.site-b.site))

def crosses (joint : Pair) (L R : List Charge) := L.all fun a => R.all (clears joint a)

theorem clear_sound {v : Pair} {a b : Charge} (pass : clears v a b)
    (left : decode a.site ≠ decode v) (right : decode b.site ≠ decode v) :
    0 < dist (decode a.site) (decode b.site) ∧
    max (toll a) (toll b) ≤ dist (decode a.site) (decode b.site) := by
  simp only [clears,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  rcases pass with (e|e)|⟨⟨safe,cmp0⟩,cost⟩
  · exact (left (congrArg decode e)).elim
  · exact (right (congrArg decode e)).elim
  have cmp := (top_sound a.level b.level cmp0).trans
    (show amount (top a.level b.level) ≤ dist (decode a.site) (decode b.site) by
      rw [gap];exact mul_le_mul_of_nonneg_left (above_sound cost) unit_pos.le)
  have large : err ≤ amount a.level := by rw [← rate];exact mul_le_mul_of_nonneg_left (between_sound safe) unit_pos.le
  exact ⟨err_pos.trans_le (large.trans ((le_max_left _ _).trans cmp)),cmp⟩

theorem PairRow {L R : List Charge} {ls rs : Finset Plane} {v : Pair}
    (p : Layout s A P) (q : Layout t B Q)
    (fl : Row s A ls L) (fr : Row t B rs R)
    (hl : decode v ∈ ls) (hr : decode v ∈ rs) (sl : ls ⊆ s) (sr : rs ⊆ t)
    (check : crosses v L R) :
    Layout (s ∪ t) (fuse s (decode v) A B) (P++Q) := by
  have comparison {x y : Plane} (hx : x ∈ s) (hy : y ∈ t)
      (ex : x ≠ decode v) (ey : y ≠ decode v) :
      0 < dist x y ∧ max (A x (decode v)) (B (decode v) y) ≤ dist x y := by
    obtain ⟨u,mu,rfl,h⟩ := fl x hx
    obtain ⟨w,mw,rfl,h'⟩ := fr y hy
    have reason := clear_sound (List.all_eq_true.mp (List.all_eq_true.mp check _ mu) _ mw) ex ey
    have sym : B (decode v) (decode w.site) = B (decode w.site) (decode v) := by
      rw [← q.tracks _ (sr hr) _ hy,← q.tracks _ hy _ (sr hr),(ultra t).symm]
    rw [sym]
    exact ⟨reason.1,(max_le_max (h _ hl) (h' _ hr)).trans reason.2⟩
  have meet : s ∩ t = {decode v} := by
    ext y
    rw [mem_inter,mem_singleton]
    refine ⟨fun ⟨ha,hb⟩ => ?_,fun e => e.symm ▸ ⟨sl hl,sr hr⟩⟩
    by_contra bad
    have pos := (comparison ha hb bad bad).1
    rw [dist_self] at pos;linarith
  refine .join ⟨rfl,meet,Images.two p,Images.two q⟩ p q ?_
  intro x hx y hy
  by_cases ex : x=decode v
  · subst x
    rw [← p.tracks _ hx _ hx,← q.tracks _ (sr hr) _ hy,(ultra s).self,max_eq_right ((ultra t).nonneg _ _)]
    exact under (sr hr) hy
  by_cases ey : y=decode v
  · subst y
    rw [← q.tracks _ hy _ hy,← p.tracks _ hx _ (sl hl),(ultra t).self,max_eq_left ((ultra s).nonneg _ _)]
    exact under hx (sl hl)
  exact (comparison hx hy ex ey).2


def records (a : Pose) (cost : Alg) : List Charge := tips.map fun i => ⟨a.atN i,cost⟩
def extra (a : Pose) (cost : Alg) : List Charge := ([1,2,3,4,5] : List ℕ).map fun i => ⟨a.atN i,cost⟩

def Ready (L : List Pose) := L.all Pose.safe
def tree (L : List Pose) := L.map Pose.realize

theorem pays {a : Pose} (h : a.safe) :
    Row a.realize.sites a.realize.threshold a.realize.sites (records a a.radius) := by
  intro x hx
  obtain ⟨i,mi,rfl⟩ := (a.site_mem h).mp hx
  refine ⟨_,List.mem_map.mpr ⟨i,mi,rfl⟩,rfl,?_⟩
  intro y _
  change a.realize.threshold _ _ ≤ amount a.radius
  rw [← a.size h,Block.threshold]
  split
  · exact a.realize.pos.le
  exact le_rfl

theorem index_in (a : Pose) (ok : a.safe) {i : ℕ} (hi : i ∈ tips) :
    decode (a.atN i) ∈ a.realize.sites := (a.site_mem ok).mpr ⟨_,hi,rfl⟩

structure Body (root : Pose) (L : List Pose) (rows : List Charge) : Prop where
  safe : root.safe
  count : ∃ s A, Layout s A (tree L) ∧ root.realize.sites ⊆ s ∧ Row s A root.realize.sites rows
  allSafe : Ready L

theorem body_single (a : Pose) (h : a.safe) : Body a [a] (records a a.radius) :=
  ⟨h,⟨_,_,.one _,Subset.rfl,pays h⟩,by simp [Ready,h]⟩

theorem Body.sprout {c b : Pose} {L : List Pose} {old : List Charge}
    (prev : Body c L old) (hb : b.safe)
    (joint : decode b.anchor ∈ c.realize.sites)
    (pass : crosses b.anchor old (records b b.radius))
    (high : checkTop c.radius b.radius) :
    Body c (L++[b]) (old++extra b (top c.radius b.radius)) := by
  obtain ⟨s,A,l,sub,tolls⟩ := prev.count
  have mark : decode b.anchor ∈ b.realize.sites := by
    simpa only [zero_key] using index_in b hb (show 0 ∈ tips by simp [tips])
  have join := PairRow l (.one b.realize) tolls (pays hb) joint mark sub Subset.rfl pass
  refine ⟨prev.safe,⟨_,_,by rw [tree,List.map_append,List.map_singleton];exact join,
    sub.trans subset_union_left,?_⟩,by simp [Ready,List.all_append,show L.all Pose.safe from prev.allSafe,hb]⟩
  intro x hx
  by_cases prior : x ∈ s
  · obtain ⟨i,mi,aliasEq,under⟩ := tolls _ prior
    refine ⟨_,List.mem_append_left _ mi,aliasEq,?_⟩
    intro y my
    rw [Assembly.fuse,ite_eq_left prior,ite_eq_left (sub my)]
    exact under _ my
  have isNew := (mem_union.mp hx).resolve_left prior
  obtain ⟨i,mi,rfl⟩ := (b.site_mem hb).mp isNew
  have ev : i ∈ [1,2,3,4,5] := by
    have apart : i ≠ 0 := by
      intro e;subst i;rw [zero_key] at prior;exact prior (sub joint)
    simpa [tips,apart] using mi
  refine ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨i,ev,rfl⟩),rfl,?_⟩
  intro y my
  have bill := top_sound c.radius b.radius high
  rw [← c.size prev.safe,← b.size hb] at bill
  refine le_trans ?_ bill
  rw [Assembly.fuse,ite_eq_right prior,ite_eq_left (sub my),max_comm]
  refine max_le_max ?_ ?_
  · have cmp := (l.tracks _ (sub joint) _ (sub my)).symm
    exact cmp.le.trans ((restrict sub joint my).trans (by rw [c.realize.level_eq _ joint _ my,Block.threshold];split <;> linarith [c.realize.pos]))
  unfold Block.threshold;split <;> linarith [b.realize.pos]

theorem Body.meet {c b : Pose} {L R : List Pose} {U W : List Charge}
    (l : Body c L U) (r : Body b R W) (e : c.anchor=b.anchor)
    (pass : crosses c.anchor U W) :
    ∃ s A, Layout s A (tree (L++R)) ∧ decode c.anchor ∈ s ∧ Room (tree (L++R)) err := by
  obtain ⟨s,A,u,sub,h⟩ := l.count
  obtain ⟨t,B,v,sub',g⟩ := r.count
  have ini (x : Pose) (ok : x.safe) : decode x.anchor ∈ x.realize.sites := by
    simpa only [zero_key] using index_in x ok (show 0 ∈ tips by simp [tips])
  have joint := ini c l.safe
  refine ⟨s ∪ t,fuse s (decode c.anchor) A B,by rw [tree,List.map_append];exact PairRow u v h g joint (by rw [e];exact ini b r.safe) sub sub' pass,mem_union_left _ (sub joint),?_⟩
  have safe : (L++R).all Pose.safe = true := by
    rw [List.all_append];simp [show L.all Pose.safe from l.allSafe,show R.all Pose.safe from r.allSafe]
  intro a ma
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp ma
  have ok := List.all_eq_true.mp safe y my
  rw [y.size ok];exact y.valid ok


inductive Side where
  | seed (x : Pose)
  | attach (t : Side) (i : ℕ) (h : Alg) (face : Face)

def Side.root : Side → Pose
  | .seed a => a
  | .attach a _ _ _ => a.root

def armPose (a : Pose) (i : ℕ) (h : Alg) (f : Face) : Pose := ⟨a.atN i,h,f,a.twist⟩
def Side.list : Side → List Pose
  | .seed a => [a]
  | .attach r i h f => r.list ++ [armPose r.root i h f]

def Side.rows : Side → List Charge
  | .seed a => records a a.radius
  | .attach r i h f =>
    let b := armPose r.root i h f
    r.rows ++ extra b (top r.root.radius b.radius)

def Side.audit : Side → Bool
  | .seed a => a.safe
  | .attach r i h f =>
    let b := armPose r.root i h f
    r.audit && decide (i ∈ tips) && b.safe && crosses b.anchor r.rows (records b b.radius) &&
      checkTop r.root.radius b.radius

theorem Side.correct (s : Side) (test : s.audit) : Body s.root s.list s.rows := by
  induction s with
  | seed a => exact body_single a test
  | attach prev i h f ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨old,mem⟩,size⟩,pass⟩,cost⟩ := test
    exact (ih old).sprout size (index_in prev.root (ih old).safe mem) pass cost

end Oct.Example
#print axioms Oct.Example.Body.meet
#print axioms Oct.Example.Side.correct
