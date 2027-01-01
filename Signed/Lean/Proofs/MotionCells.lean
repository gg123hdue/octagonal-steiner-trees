import MotionBoundary

/-! Realize a recursive subdivision as an ear-grown abstract polygon
on exactly the same labels. All of its edges belong to the active set.
This construction makes no assertion about planar embedding. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Cells
open Number

variable {V : Type} [DecidableEq V] {A : Arcs} {o : ℕ → V}
  {D E : Complex V} {a b c n : ℕ}

def Link (A : Arcs) (o : ℕ → V) (x y : V) : Prop :=
  ∃ e ∈ A, Pair (o e.1) (o e.2) x y

omit [DecidableEq V] in
theorem directly (o : ℕ → V) (h : (a,b) ∈ A) : Link A o (o a) (o b) :=
  ⟨_,h,Or.inl ⟨rfl,rfl⟩⟩

omit [DecidableEq V] in
theorem flip {x y : V} (h : Link A o x y) : Link A o y x := by
  obtain ⟨e,k,p⟩ := h
  refine ⟨e,k,?_⟩
  unfold Pair at *
  grind

structure Good (A : Arcs) (o : ℕ → V) (D : Complex V) : Prop where
  polygon : Polygon D
  links : ∀ x y, x ≠ y → Edge D x y → Link A o x y

theorem single_links {x y z : V} (xy : Link A o x y) (yz : Link A o y z)
    (xz : Link A o x z) {i j : V} (hi : i ∈ ({x,y,z} : Finset V))
    (hj : j ∈ ({x,y,z} : Finset V)) (ne : i ≠ j) : Link A o i j := by
  have yx := flip xy
  have zy := flip yz
  have zx := flip xz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  grind

theorem add_triangle (ok : Good A o D)
    (base : Side D (o a) (o b)) (ne : o a ≠ o b) (fresh : o c ∉ vertices D)
    (h₁ : (a,c) ∈ A) (h₂ : (c,b) ∈ A) (h₃ : (a,b) ∈ A) :
    Good A o (glued D (o a) (o b) (o c)) := by
  obtain ⟨f,hf,ha,hb,free⟩ := base
  constructor
  · exact Polygon.ear (e:={o a,o b}) ok.polygon hf (by simp [ne])
      (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
      (fun g hg h => free g hg (h (by simp)) (h (by simp))) fresh
  · rintro x y diff ⟨f,hf,hx,hy⟩
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      exact single_links (flip (directly o h₁)) (directly o h₃)
        (directly o h₂) hx hy diff
    · exact ok.links x y diff ⟨f,h,hx,hy⟩

def Added (o : ℕ → V) (a b : ℕ) (D E : Complex V) : Prop :=
  ∀ x, x ∈ vertices E ↔ x ∈ vertices D ∨ ∃ i, a < i ∧ i < b ∧ x = o i

def OpenInterval (o : ℕ → V) (a b : ℕ) (D : Complex V) : Prop :=
  ∀ i, a < i → i < b → o i ∉ vertices D

def Attach (A : Arcs) (o : ℕ → V) (n a b : ℕ) : Prop :=
  b < n → ∀ D : Complex V, Good A o D → Side D (o a) (o b) → OpenInterval o a b D →
    ∃ E, Good A o E ∧ Added o a b D E ∧
      ∀ x y, x ≠ y → Side D x y → ¬Pair (o a) (o b) x y → Side E x y

theorem combine {F : Complex V} (ac : a < c) (cb : c < b) (hc : o c ∈ vertices D)
    (left : Added o a c D E) (right : Added o c b E F) : Added o a b D F := by
  intro x
  rw [right, left]
  constructor
  · rintro ((old|⟨i,hi,hj,rfl⟩)|⟨i,hi,hj,rfl⟩)
    · exact Or.inl old
    · exact Or.inr ⟨i,hi,hj.trans cb,rfl⟩
    · exact Or.inr ⟨i,ac.trans hi,hj,rfl⟩
  · rintro (old|⟨i,hi,hj,rfl⟩)
    · exact Or.inl (Or.inl old)
    rcases lt_trichotomy i c with k|k|k
    · exact Or.inl (Or.inr ⟨i,hi,k,rfl⟩)
    · exact Or.inl (Or.inl (k.symm ▸ hc))
    · exact Or.inr ⟨i,k,hj,rfl⟩

def Distinct (o : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → o i ≠ o j

theorem both (inj : Distinct o n) (ac : a < c) (cb : c < b) (bn : b < n)
    (ok : Good A o D) (sl : Side D (o a) (o c)) (sr : Side D (o c) (o b))
    (fresh : ∀ i, a < i → i < b → i ≠ c → o i ∉ vertices D)
    (left : Attach A o n a c) (right : Attach A o n c b) :
    ∃ F, Good A o F ∧ Added o a b D F ∧
      ∀ x y, x ≠ y → Side D x y → x ≠ o c → y ≠ o c → Side F x y := by
  obtain ⟨E,okE,addedE,sideE⟩ := left (cb.trans bn) D ok sl
    (fun i hi hj => fresh i hi (hj.trans cb) hj.ne)
  have side : Side E (o c) (o b) := by
    apply sideE _ _ (inj c b cb bn) sr
    rintro (⟨u,_⟩|⟨_,v⟩)
    · exact (inj a c ac (cb.trans bn)) u.symm
    · exact (inj a b (ac.trans cb) bn) v.symm
  have clear : OpenInterval o c b E := by
    intro i hi hj hmem
    rcases (addedE _).mp hmem with h|⟨j,_,jc,h⟩
    · exact fresh i (ac.trans hi) hj hi.ne' h
    · exact inj j i (jc.trans hi) (hj.trans bn) h.symm
  obtain ⟨F,okF,addedF,sideF⟩ := right bn E okE side clear
  refine ⟨F,okF,combine ac cb (side_vertices sr).1 addedE addedF,?_⟩
  intro x y ne old h₁ h₂
  apply sideF _ _ ne
  · exact sideE _ _ ne old (fun h => h.elim (fun k => h₂ k.2) (fun k => h₁ k.1))
  · exact fun h => h.elim (fun k => h₁ k.1) (fun k => h₂ k.2)

theorem attach (inj : Distinct o n) (h : Fills A a b) : Attach A o n a b := by
  induction h with
  | @side i h =>
    intro _ D ok _ _
    exact ⟨D,ok,fun x => ⟨Or.inl,fun e => e.elim id
      (by rintro ⟨_,_,_,_⟩; omega)⟩,fun _ _ _ s _ => s⟩
  | @split a c b base ac cb l r hl hr =>
    intro bn D ok side clean
    have fresh := clean c ac cb
    have ad := inj a c ac (cb.trans bn)
    have bd := (inj c b cb bn).symm
    let P := glued D (o a) (o b) (o c)
    have good : Good A o P := add_triangle ok side (inj a b (ac.trans cb) bn)
      fresh l.root r.root base
    have sl : Side P (o a) (o c) := side_swap ((new_side fresh ad).mpr (Or.inl rfl))
    have sr : Side P (o c) (o b) := (new_side fresh bd).mpr (Or.inr rfl)
    have clear : ∀ i, a < i → i < b → i ≠ c → o i ∉ vertices P := by
      intro i hi hj ne hmem
      rw [show vertices P = _ from membership side (o c)] at hmem
      have e := (Finset.mem_insert.mp hmem).resolve_right (clean _ hi hj)
      rcases lt_or_gt_of_ne ne with k | k
      · exact inj i c k (cb.trans bn) e
      · exact inj c i k (hj.trans bn) e.symm
    obtain ⟨F,okF,addF,keep⟩ := both inj ac cb bn good sl sr clear hl hr
    refine ⟨F,okF,?_,?_⟩
    · intro x
      rw [addF,show vertices P = _ from membership side (o c), Finset.mem_insert]
      exact ⟨fun h => h.elim (fun k => k.elim
          (fun e => Or.inr ⟨c,ac,cb,e⟩) Or.inl) Or.inr,
        fun h => h.elim (fun k => Or.inl (Or.inr k)) Or.inr⟩
    · intro x y ne old pair
      obtain ⟨hx,hy⟩ := side_vertices old
      exact keep _ _ ne ((old_side side fresh hx hy ne).mpr ⟨old,pair⟩)
        (old_ne fresh hx) (old_ne fresh hy)

theorem triangulate (inj : Distinct o n) (hn : 3 ≤ n)
    (cover : ∀ x, ∃ i < n, o i = x) (fill : Fills A 0 (n-1)) :
    ∃ D : Complex V, Good A o D ∧ ∀ x, x ∈ vertices D := by
  generalize he : n-1 = t at fill
  cases fill with
  | side => omega
  | @split _ c _ base ac cb l r =>
    have bn : t < n := by omega
    have ad := inj 0 c ac (cb.trans bn)
    have bd := inj c t cb bn
    have ab := inj 0 t (ac.trans cb) bn
    let D : Complex V := {{o 0, o c, o t}}
    have good : Good A o D := by
      refine ⟨Polygon.start (by simp [ad,bd,ab]),?_⟩
      rintro x y ne ⟨f,hf,hx,hy⟩
      have eq := Finset.mem_singleton.mp hf
      subst f
      exact single_links (directly o l.root) (directly o r.root) (directly o base) hx hy ne
    have sl : Side D (o 0) (o c) := by
      exact ⟨_,Finset.mem_singleton_self _,by simp,by simp,fun _ h _ _ => Finset.mem_singleton.mp h⟩
    have sr : Side D (o c) (o t) := by
      exact ⟨_,Finset.mem_singleton_self _,by simp,by simp,fun _ h _ _ => Finset.mem_singleton.mp h⟩
    have fresh : ∀ i, 0 < i → i < t → i ≠ c → o i ∉ vertices D := by
      intro i hi hj ne
      have diff : o i ≠ o c := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact inj _ _ h (cb.trans bn)
        · exact (inj _ _ h (hj.trans bn)).symm
      simp [D,vertices,(inj 0 i hi (hj.trans bn)).symm,diff,inj i t hj bn]
    obtain ⟨E,ok,added,_⟩ := both inj ac cb bn good sl sr fresh (attach inj l) (attach inj r)
    refine ⟨E,ok,?_⟩
    intro x
    obtain ⟨i,hi,rfl⟩ := cover x
    rw [added]
    by_cases iz : i = 0
    · subst i; exact Or.inl (side_vertices sl).1
    by_cases ib : i = t
    · subst i; exact Or.inl (side_vertices sr).2
    exact Or.inr ⟨i,by omega, by omega,rfl⟩

end Oct.Motion.Cells
