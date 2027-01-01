import BridgeSelectedStar
/-! Pairwise tests in the chosen network rule out contracted junctions outside the four-leaf case. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {names : Option M ↪ W}
variable {lift : Node M J → A.Pt} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

open Collapse
open Oct.Arbor (anchors)

namespace Selected

private theorem three_codes {D : Set Code} {i j k : Code}
    (kind : Triad D) (a : i ∈ D) (b : j ∈ D) (c : k ∈ D)
    (nj : j ≠ i) (nk : k ≠ i) (jk : k ≠ j) (v : Code) (hv : v ∈ D) :
    v=i ∨ v=j ∨ v=k := by
  obtain ⟨s,h⟩ := kind
  have xi := (h i).mp a
  have xj := (h j).mp b
  have xk := (h k).mp c
  have xv := (h v).mp hv
  have ij : j.2 ≠ i.2 := fun e => nj (Prod.ext (xj.trans xi.symm) e)
  have ki : k.2 ≠ i.2 := fun e => nk (Prod.ext (xk.trans xi.symm) e)
  have kj : k.2 ≠ j.2 := fun e => jk (Prod.ext (xk.trans xj.symm) e)
  have tr : ∀ (x y z w : Fin 3), y ≠ x → z ≠ x → z ≠ y →
      w=x ∨ w=y ∨ w=z := by decide
  have one := tr i.2 j.2 k.2 v.2 ij ki kj
  exact one.imp (Prod.ext (xv.trans xi.symm))
    (Or.imp (Prod.ext (xv.trans xj.symm)) (Prod.ext (xv.trans xk.symm)))


variable [Fintype M] [Fintype J]
  (h : Selected T A p names lift t len)
include h

theorem different (i j : h.fibres.Arm x) (ne : i ≠ j) : h.far x i ≠ h.far x j := by
  obtain ⟨a,_,pos,eq⟩ := h.arm i
  have b := (h.arm j).1
  intro same
  rw [← same] at b
  exact ne (Subtype.ext (h.extract.unique a b (pos.trans_eq eq.symm)))

theorem across_ne (i : h.fibres.Arm x) (j : h.fibres.Arm y)
    (xy : x ≠ y) (away : h.far x i ≠ y) : i.val ≠ j.val := by
  intro eq
  have hit := (h.arm j).2.1
  rw [← eq] at hit
  rcases (h.arm i).1 with r|r
  · rw [r] at hit
    exact hit.elim (fun e => xy e.symm) (fun e => away e.symm)
  · rw [r] at hit
    exact hit.elim (fun e => away e.symm) (fun e => xy e.symm)

theorem opposite {e : M ⊕ J} (xy : x ≠ y)
    (link : (h.fibres.src e=x ∧ h.fibres.dst e=y) ∨
      (h.fibres.dst e=x ∧ h.fibres.src e=y)) :
    ∃ (a : h.fibres.Arm x) (b : h.fibres.Arm y),
    a.val=e ∧ b.val=e ∧ h.far x a=y ∧ h.far y b=x ∧
      h.fibres.code y b = reverse (h.fibres.code x a) := by
  rcases link with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨⟨e,.inl ⟨a,fun eq => xy (eq.symm.trans b)⟩⟩,
      ⟨e,.inr ⟨b,fun eq => xy (a.symm.trans eq)⟩⟩,rfl,rfl,?_,?_,?_⟩ <;>
      simp [far,Fibres.code,reverse,a,b,xy]
  · refine ⟨⟨e,.inr ⟨a,fun eq => xy (eq.symm.trans b)⟩⟩,
      ⟨e,.inl ⟨b,fun eq => xy (a.symm.trans eq)⟩⟩,rfl,rfl,?_,?_,?_⟩ <;>
      simp [far,Fibres.code,reverse,a,b,Ne.symm xy]

theorem three (xy : x ≠ y) (a i : h.fibres.Arm x) (b j : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) :
    Extract (A.oct p) ((anchors A names).image (asPoint A.faces)) h.bonds
      [i.val,a.val,j.val] [(x,h.far x i),(x,y),(y,h.far y j)] := by
  have ai : i.val ≠ a.val := fun eq => ia (Subtype.ext eq)
  have aj : a.val ≠ j.val := fun eq => jb (Subtype.ext (eq.symm.trans same))
  have ij := h.across_ne i j xy (by rw [← span];exact h.different i a ia)
  have top := (h.arm a).1
  rw [span] at top
  have first := h.extract.pick (by simp) (h.arm j).1
  have second := first.pick (by simp [aj]) top
  exact second.pick (by simp [ai,ij]) (h.arm i).1

theorem share (xy : x ≠ y) (a i : h.fibres.Arm x) (b j : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) :
    Patch (A.oct p) x (h.far x i) (h.far y j) y y := by
  obtain ⟨R,k,_,_⟩ := (h.three xy a i b j same span ia jb).finish
  exact k.bridge

variable [Finite W]

theorem all_three (near : Nonempty (h.fibres.Centres y))
    (kind : Triad (h.fibres.starAt y))
    (b j k : h.fibres.Arm y) (jb : j ≠ b) (kb : k ≠ b) (kj : k ≠ j)
    (z : h.fibres.Arm y) : z=b ∨ z=j ∨ z=k := by
  obtain ⟨s⟩ := h.local_star near
  have g := three_codes kind ⟨b,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩
    (s.injective.ne jb) (s.injective.ne kb) (s.injective.ne kj) _ ⟨z,rfl⟩
  exact g.imp (fun h => s.injective h) (Or.imp (fun h => s.injective h) (fun h => s.injective h))

theorem four (xy : x ≠ y) (near : Nonempty (h.fibres.Centres y))
    (kind : Triad (h.fibres.starAt y))
    (a i : h.fibres.Arm x) (b j k : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) (kb : k ≠ b) (kj : k ≠ j) :
    Patch (A.oct p) x (h.far x i) (h.far y j) (h.far y k) y := by
  have away : h.far x i ≠ y := by rw [← span]; exact h.different i a ia
  have ki := Ne.symm (h.across_ne i k xy away)
  have ka : k.val ≠ a.val := fun eq => kb (Subtype.ext (eq.trans same))
  have kj' : k.val ≠ j.val := fun eq => kj (Subtype.ext eq)
  have three := h.three xy a i b j same span ia jb
  obtain ⟨R,g,_,indices⟩ := (three.pick (by simp [ki,ka,kj']) (h.arm k).1).finish
  have best : Least (A.oct p) ((anchors A names).image (asPoint A.faces))
      ((x,h.far x i)::(x,y)::(y,h.far y j)::(y,h.far y k)::R) :=
    g.perm (List.perm_middle (l₁:=[(x,h.far x i),(x,y),(y,h.far y j)]) (l₂:=R)).symm
  have nw (w : h.fibres.Arm y) : h.far y w ≠ y := by
    obtain ⟨_,_,pos,price⟩ := h.arm w
    intro eq
    rw [eq,show A.oct p y y=0 from (A.polygon.travel _).refl _] at price
    exact pos.ne price
  refine best.slide xy away (nw _) (nw _) ?_ ?_
  · intro label
    obtain ⟨r,_,eq⟩ := Finset.mem_image.mp label
    exact h.nonmark near r.val eq.symm
  · intro e he hit
    obtain ⟨r,m,rfl⟩ := indices e he
    by_contra ne
    change h.fibres.src r ≠ h.fibres.dst r at ne
    have active : h.fibres.incident y r := by
      rcases hit with f|f
      · exact .inl ⟨f.symm,fun v => ne (f.symm.trans v.symm)⟩
      · exact .inr ⟨f.symm,fun v => ne (v.trans f)⟩
    apply m
    rcases h.all_three near kind b j k jb kb kj ⟨r,active⟩ with eq|eq|eq
    · have key : r=a.val := (congrArg Subtype.val eq).trans same.symm
      simp [key]
    · have key : r=j.val := congrArg Subtype.val eq
      simp [key]
    · have key : r=k.val := congrArg Subtype.val eq
      simp [key]

omit [Finite W] in
theorem far_at (i : h.fibres.Arm x) :
    along t (A.coords p x) (h.fibres.code x i) (len i.val) =
      A.coords p (h.far x i) := by
  rw [along,← h.radial]
  abel

theorem adjacent (xy : x ≠ y) (hx : Nonempty (h.fibres.Centres x))
    (hy : Nonempty (h.fibres.Centres y))
    (a : h.fibres.Arm x) (b : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (back : h.fibres.code y b = reverse (h.fibres.code x a)) :
    Neighbour t (h.fibres.starAt x) (h.fibres.starAt y) (h.fibres.code x a) := by
  refine ⟨A.coords p x,len a.val,(h.arm a).2.2.1,?_⟩
  rintro _ ⟨i,rfl⟩ p' _ ⟨j,rfl⟩ v z zj zb what
  have ia : i ≠ a := fun eq => p' (congrArg _ eq)
  have jb : j ≠ b := fun eq => v ((congrArg _ eq).trans back)
  have ready : Admits A p x y := by rw [← span]; exact h.toward hx a
  have left : Admits A p x (h.far x i) := h.toward hx i
  have right : Admits A p y (h.far y j) := h.toward hy j
  by_cases quad : Quad t (h.fibres.starAt y)
  · refine ⟨len i.val,len j.val,0,(h.arm i).2.2.1,(h.arm j).2.2.1,le_rfl,fun _ => rfl,?_⟩
    rw [h.far_at i,h.far_at a,span,h.far_at j,along,zero_smul,add_zero]
    exact Admits.fixed_pair (h.centre hx) (h.centre hy) ready left right
      (Admits.self (h.centre hy)) h.pos (h.share xy a i b j same span ia jb)
  · obtain ⟨k,rfl⟩ := what.resolve_right quad
    have kb : k ≠ b := fun eq => zb ((congrArg _ eq).trans back)
    have kj : k ≠ j := fun eq => zj (congrArg _ eq)
    have kind := (h.limits hy).resolve_right quad
    refine ⟨len i.val,len j.val,len k.val,(h.arm i).2.2.1,(h.arm j).2.2.1,
      h.nonneg _,fun q => (quad q).elim,?_⟩
    rw [h.far_at i,h.far_at a,span,h.far_at j,h.far_at k]
    exact Admits.fixed_pair (h.centre hx) (h.centre hy) ready left right
      (h.toward hy k) h.pos (h.four xy hy kind a i b j k same span ia jb kb kj)

theorem minimality : h.fibres.Minimal t := by
  refine ⟨h.leaves,fun _ hx => h.local_star hx,?_⟩
  intro x y xy hx hy e link
  obtain ⟨a,b,ea,eb,span,_,back⟩ := h.opposite xy link
  have near := h.adjacent xy hx hy a b (ea.trans eb.symm) span back
  rw [Fibres.code,ea] at near
  split at near <;> rename_i k
  · rw [ite_eq_left k]
    exact near
  · rw [ite_eq_right k]
    exact near

theorem full (not_four : Fintype.card (Option M) ≠ 4) : ∀ e, 0 < len e := by
  rcases h.drawing.dichotomy h.minimality with ⟨_,pos⟩|⟨bad,_⟩
  · exact pos
  · exact (not_four bad).elim

end Selected

variable [Fintype M] [Fintype J] [Finite W]

theorem Frozen.selected_nonfour (h : Frozen T A names p t len lift)
    (pos : Positive A.faces (dev p))
    (level : 1 ≤ alpha * plain A.faces (anchors A names) p)
    (many : 2 ≤ Fintype.card M) (not_four : Fintype.card (Option M) ≠ 4)
    (apart : ∀ j i, lift (joint j) ≠ lift (leaf i)) : Live T A p len lift := by
  have k : Selected T A p names lift t len := ⟨h,pos,level,apart⟩
  exact h.recover pos many (k.full not_four) k.junction (h.clean_rods pos level)

/-- No unsplittability hypothesis on competing networks is needed. -/
theorem Frozen.selected_live (h : Frozen T A names p t len lift)
    (pos : Positive A.faces (dev p))
    (level : 1 ≤ alpha * plain A.faces (anchors A names) p)
    (many : 6 ≤ Fintype.card M)
    (apart : ∀ j i, lift (joint j) ≠ lift (leaf i)) : Live T A p len lift :=
  h.selected_nonfour pos level (by omega) (by rw [Fintype.card_option]; omega) apart

end Oct.Bridge.Rooted
