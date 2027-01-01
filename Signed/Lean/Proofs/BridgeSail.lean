import BridgeFaces
/-! Exact pricing and division of a finitely subdivided lifted chord. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Motion (mix Mesh)


namespace Split

variable {W : Type} {D : Complex W} {u : ℝ → Point D}
  {a b c : ℝ} {L : List (ℝ × ℝ × Face D)}

theorem divide (l : Split u a b L) (mem : c ∈ Set.Icc a b) :
    ∃ l r, Split u a c l ∧ Split u c b r := by
  induction l with
  | nil a =>
    have eq := mem.1.antisymm mem.2
    subst c
    exact ⟨_,_,.nil a,.nil a⟩
  | @cons a t b F tail at' ft rest ih =>
    rcases lt_trichotomy c t with ht|rfl|ht
    · have r : Split u c b ((c,t,F)::tail) :=
        .cons ht (fun _ h => ft _ ⟨mem.1.trans h.1,h.2⟩) rest
      rcases mem.1.eq_or_lt with rfl|h
      · exact ⟨_,_,.nil _,r⟩
      · exact ⟨[(a,c,F)],_,.cons h (fun _ w => ft _ ⟨w.1,w.2.trans ht.le⟩) (.nil _),r⟩
    · exact ⟨[(a,c,F)],_,.cons at' ft (.nil _),rest⟩
    · obtain ⟨l,r,h,k⟩ := ih ⟨ht.le,mem.2⟩
      exact ⟨(a,t,F)::l,r,.cons at' ft h,k⟩

end Split

namespace Trail

variable {W : Type} [DecidableEq W] {A : Mesh W} {p : W → ℝ × ℝ}
  {x y : A.Pt} {γ : ℝ → A.Pt} {a b s : ℝ} {L : List (ℝ × ℝ × Face A.faces)}

theorem chord (h : A.StraightEdge p x y γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    N (A.coords p (γ a) - A.coords p (γ b)) =
      (b-a) * N (A.coords p x - A.coords p y) := by
  rw [h.line _ ⟨ha,hab.trans hb⟩,h.line _ ⟨ha.trans hab,hb⟩]
  exact Mesh.mix_norm (p,A.coords p x,A.coords p y) hab

theorem price (h : A.StraightEdge p x y γ)
    (l : Split γ a b L) (ha : 0 ≤ a) (hb : b ≤ 1) :
    A.oct p (γ a) (γ b) = (b-a) * N (A.coords p x - A.coords p y) := by
  have lower : (b-a) * N (A.coords p x - A.coords p y) ≤ A.oct p (γ a) (γ b) := by
    rw [← chord h ha l.le hb]
    exact (A.polygon.joined _ _ _).chord
  suffices A.oct p (γ a) (γ b) ≤ (b-a) * N (A.coords p x - A.coords p y)
    from le_antisymm this lower
  clear lower
  induction l with
  | nil a =>
    obtain ⟨F,fa⟩ := panel_cover (γ a)
    rw [A.oct_panel p fa fa,chord h ha le_rfl hb]
  | @cons a c b F L ac f rest ih =>
    have fc := f c ⟨ac.le,le_rfl⟩
    have fa := f a ⟨le_rfl,ac.le⟩
    have step := A.oct_triangle p (γ a) (γ c) (γ b)
    rw [A.oct_panel p fa fc,chord h ha ac.le (rest.le.trans hb)] at step
    linarith [ih (ha.trans ac.le) hb]

theorem geodesic (h : A.StraightEdge p x y γ) (l : Split γ 0 1 L)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (pos : 0 < N (A.coords p x - A.coords p y)) :
    A.oct p x (γ s) < A.oct p x y ∧ A.oct p (γ s) y < A.oct p x y ∧
      A.oct p x (γ s) + A.oct p (γ s) y ≤ A.oct p x y := by
  obtain ⟨_,_,a,b⟩ := l.divide (c:=s) ⟨hs.1.le,hs.2.le⟩
  have left := price h a le_rfl hs.2.le
  have right := price h b hs.1.le le_rfl
  have total := price h l le_rfl le_rfl
  rw [h.start] at left
  rw [h.finish] at right
  rw [h.start,h.finish] at total
  rw [left,right,total]
  exact ⟨mul_lt_mul_of_pos_right (by linarith [hs.2]) pos,
    mul_lt_mul_of_pos_right (by linarith [hs.1]) pos,by linarith⟩

end Trail

end Oct.Bridge.Rooted
