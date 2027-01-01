import OctFillMotion

/-! Only nonlocal pairs at equality need a first-order test. On a route
through such a pair, only blocks exactly at the old bottleneck contribute
to its first-order fee. -/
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
open Oct.Fill

def external (a : Block) (x y : Plane) :=
  (x=a.place p₅ ∧ y∉a.sites) ∨ (y=a.place p₅ ∧ x∉a.sites)

def allowed (h : Velocity) (L r : ℝ) (b : Block) : Bool :=
  decide (b.scale = L → h.rate b ≤ r)

def Good (s : Finset Plane) (P : List Block) (h : Velocity) (a : Block) :=
  ∀ x y, Remote s P x y →
    ∃ (G : V →ₗ[ℝ] ℝ) (bill : ℝ), (∀ v, G v ≤ N v) ∧
      G (x.pt-y.pt)=dist x y ∧ bill ≤ G (h.delta x-h.delta y) ∧
      (external a x y → bill < G (h.delta x-h.delta y)) ∧
      Route (P.filter (allowed h (dist x y) bill)) (dist x y) x y

variable {h : Velocity}

theorem lower_line {x y : Plane} (h : Velocity) (pos : 0<k) :
    dist x y+k * (-N (h.delta x-h.delta y)) ≤ dist (move h k x) (move h k y) := by
  have identity : (move h k x).pt - (move h k y).pt =
      x.pt-y.pt+k • (h.delta x-h.delta y) := by simp only [move];module
  rw [Plane.dist_def,Plane.dist_def,identity]
  have bound := N_add_le (x.pt-y.pt+k • (h.delta x-h.delta y)) (-(k • (h.delta x-h.delta y)))
  rw [add_neg_cancel_right,N_neg,N_smul,abs_of_pos pos] at bound
  linarith only [bound]

theorem to_site {a : Block} (lock : Anchored h P) (act : ∀ b∈P, linear h k b)
    (mem : a∈P) (hx : x∈a.sites) : move h k x∈(driftBlock h k a).sites := by
  rw [membership lock (act _ mem) mem]
  exact mem_image_of_mem _ hx

theorem transport {r : ℝ} (good : Anchored h P)
    (act : ∀ b∈P, linear h k b) (fee : ∀ b∈Q, (driftBlock h k b).scale ≤ D)
    (sub : ∀ b∈Q, b∈P) (path : Route Q r x y) :
    Route (P.map (driftBlock h k)) D (move h k x) (move h k y) := by
  induction path with
  | refl => exact .refl _
  | @hop u v b mb _ from1 to1 =>
    have old := sub b mb
    exact .hop (List.mem_map_of_mem old) (fee _ mb) (to_site good act old from1) (to_site good act old to1)
  | trans _ _ i j => exact i.trans j

def OpenPair (h : Velocity) (P : List Block) (a : Block) (x y : Plane) (e : ℝ) :=
  ∃ cost : ℝ, cost ≤ dist (move h e x) (move h e y) ∧
    (external a x y → cost < dist (move h e x) (move h e y)) ∧
    Route (P.map (driftBlock h e)) cost (move h e x) (move h e y)

theorem lift_cut {r price slope : ℝ} (lock : Anchored h P) (path : Route Q r x y)
    (sub : ∀ b∈Q, b∈P)
    (cap : ∀ b∈Q, b.scale ≤ r → b.scale=r → h.rate b ≤ price)
    (strict : price ≤ slope)
    (strict' : external a x y → price < slope)
    (support : ∀ e>0, r+e*slope ≤ dist (move h e x) (move h e y)) :
    Tiny (OpenPair h P a x y) := by
  have lin := gather P.toFinset (fun b e => linear h e b) (fun a _ => linear_steps h a)
  have bound := gather Q.toFinset (fun b e => b.scale ≤ r → b.scale + e*h.rate b ≤ r + e*price) (by
    intro b hb
    rw [List.mem_toFinset] at hb
    rcases lt_trichotomy b.scale r with lt|eq|gt
    · exact (affine lt).imp fun _ _ t _ => t.le
    · exact always fun e he _ => add_le_add eq.le (mul_le_mul_of_nonneg_left (cap _ hb eq.le eq) he.le)
    exact always fun _ _ small => False.elim (gt.not_ge small))
  apply (lin.and bound).imp
  rintro e he ⟨ready,budget⟩
  refine ⟨r+e*price,(add_le_add_right (mul_le_mul_of_nonneg_left strict he.le) _).trans
    (support e he),fun req => (add_lt_add_right (mul_lt_mul_of_pos_left (strict' req) he) _).trans_le
    (support e he),?_⟩
  have active (b : Block) (hb : b∈P) := ready b (List.mem_toFinset.mpr hb)
  have carry {u v : Plane} (each : Route Q r u v) :
      Route (P.map (driftBlock h e)) (r+e*price) (move h e u) (move h e v) := by
    induction each with
    | refl => exact .refl _
    | @hop u v b mb cheap one two =>
      have old := sub _ mb
      have enough := budget _ (List.mem_toFinset.mpr mb) cheap
      exact .hop (List.mem_map_of_mem old) ((active _ old).trans_le enough)
        (to_site lock active old one) (to_site lock active old two)
    | trans _ _ i j => exact i.trans j
  exact carry path

theorem remote_step (lock : Anchored h P) (good : Good s P h a)
    (ext : Remote s P x y) : Tiny (OpenPair h P a x y) := by
  obtain ⟨G,fee,bound,match',lo,hi,path⟩ := good _ _ ext
  apply lift_cut lock path (fun _ mb => (List.mem_filter.mp mb).1) _ lo hi
  · intro e _
    rw [← match',← smul_eq_mul,← map_smul,← map_add] 
    apply le_trans (bound _) 
    rw [Plane.dist_def]
    exact le_of_eq (by congr 1;change _=x.pt+e • h.delta x-(y.pt+e • h.delta y);module)
  intro b hb _ eq
  exact (decide_eq_true_eq.mp (List.mem_filter.mp hb).2) eq


theorem prune (h : Route P l x y) : Route (P.filter (fun b => decide (b.scale ≤ l))) l x y := by
  induction h with
  | refl => exact .refl _
  | hop old gap low high => exact .hop (List.mem_filter.mpr ⟨old,decide_eq_true gap⟩) gap low high
  | trans _ _ i j => exact i.trans j

theorem routes_move (p : Layout s A P) (bare : ∀ b∈P, a.place p₅∈b.sites → b=a) (lock : Anchored h P) (good : Good s P h a)
    (hx : x∈s) (hy : y∈s) : Tiny (OpenPair h P a x y) := by
  by_cases self : x=y
  · subst y
    apply always
    intro e _
    refine ⟨0,dist_nonneg,?_,.refl _⟩
    rintro (⟨rfl,no⟩|⟨rfl,no⟩) <;> exact (no (site a (by simp [Model.six]))).elim
  by_cases shared : ∃ b∈P, x∈b.sites ∧ y∈b.sites
  · obtain ⟨b,hb,v,w⟩ := shared
    have free : ¬external a x y := by
      rintro (⟨rfl,no⟩|⟨rfl,no⟩)
      · exact no ((bare _ hb v) ▸ w)
      exact no ((bare _ hb w) ▸ v)
    apply (linear_steps h b).imp
    intro e _ active
    refine ⟨dist (move h e x) (move h e y),le_rfl,fun f => (free f).elim,?_⟩
    have reach := (membership lock active hb)
    apply Route.hop (List.mem_map_of_mem hb) _
      (by rw [reach];exact mem_image_of_mem _ v) (by rw [reach];exact mem_image_of_mem _ w)
    obtain ⟨u,mu,rfl⟩ := mem_image.mp v
    obtain ⟨i,mw,rfl⟩ := mem_image.mp w
    rw [← check_terminals] at mu mw
    rw [← aligned lock active hb u mu,← aligned lock active hb i mw]
    exact (driftBlock h e b).spacing _ (site _ mu) _ (site _ mw)
      (fun eq => self (congrArg b.place ((driftBlock h e b).inj eq)))
  push Not at shared
  have charge := under hx hy
  rcases charge.eq_or_lt with same|cheap
  · exact remote_step lock good ⟨hx,hy,same,shared⟩
  let bill := -N (h.delta x-h.delta y)-1
  let r := (level s x y+dist x y)/2
  have mid : level s x y < r := by unfold r;linarith
  have low : r < dist x y := by unfold r;linarith
  let R := P.filter (fun b => decide (b.scale≤level s x y))
  have next : Route R (level s x y) x y := prune (p.route _ hx _ hy)
  apply lift_cut (price:=bill) (slope:=-N (h.delta x-h.delta y)) lock
    (next.mono (fun _ mem => mem) mid.le) (fun _ m => (List.mem_filter.mp m).1)
  · intro b mb _ eq
    exact (mid.not_ge (eq.symm.trans_le (decide_eq_true_eq.mp (List.mem_filter.mp mb).2))).elim
  · unfold bill;linarith
  · intro _;unfold bill;linarith
  exact fun e he => (show r+e*(-N (h.delta x-h.delta y)) ≤ dist x y+e*(-N (h.delta x-h.delta y)) by linarith only [low]).trans (lower_line h he)


theorem separate (h : Velocity) (x y : Plane) (ne : x≠y) :
    Tiny (fun e => move h e x ≠ move h e y) := by
  apply (affine (c:=0) (d:=-N (h.delta x-h.delta y)) (dist_pos.mpr ne)).imp
  intro e he fresh
  exact dist_pos.mp ((show 0<dist x y+e*(-N (h.delta x-h.delta y)) by linarith only [fresh]).trans_le
    (lower_line h he))

theorem distinct (h : Velocity) (s : Finset Plane) :
    Tiny (fun e => Set.InjOn (move h e) (↑s:Set Plane)) := by
  apply (gather s (fun x e => ∀ y∈s, x≠y → move h e x≠move h e y) ?_).imp
  · intro e _ ok x hx y hy eq
    exact by_contra (fun n => ok _ hx _ hy n eq)
  intro x _
  apply gather s (fun y e => x≠y → move h e x≠move h e y)
  intro y _
  by_cases apart : x=y
  · exact always fun _ _ n => (n apart).elim
  exact (separate h x y apart).imp fun _ _ yes _ => yes

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.routes_move
#print axioms Oct.Fill.Motion.distinct
