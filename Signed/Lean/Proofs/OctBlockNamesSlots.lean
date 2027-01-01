import OctBlockNamesTree

/-! The two names of a block differ by four octants. Keeping one half
of the rotation indices leaves precisely eight orientation slots per tip. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset
open scoped Classical
variable {s : Finset Plane} {a d : Block} {A : Assembly.Matrix} {P : List Block}

def Eligible (s : Finset Plane) (a : Block) :=
  a.sites ⊆ s ∧ ∀ x ∈ a.sites, ∀ y ∈ a.sites, x ≠ y → level s x y = a.scale

theorem eligible_layout (lay : Layout s A P) (m : a ∈ P) : Eligible s a :=
  ⟨sites_in_layout lay m,fun _ hx _ hy e => lay.local_level m hx hy e⟩

theorem Eligible.reverse (a₁ : Eligible s a) : Eligible s a.opposite := by
  unfold Eligible
  rw [a.opposite_sites,a.opposite_scale]
  exact a₁

abbrev NameSlot := Plane × ℕ × Bool

def slots (s : Finset Plane) : Finset NameSlot := s ×ˢ range 4 ×ˢ univ

theorem slots_card (s : Finset Plane) : (slots s).card = 8*s.card := by
  simp [slots,mul_comm]

def HasName (s : Finset Plane) (c : NameSlot) (a : Block) :=
  Eligible s a ∧ a.base = c.1.pt ∧
    ∀ v, a.orient v = spin c.2.1 (reflect c.2.2 v)

private theorem named (g : Eligible s a) {k : ℕ} {e : Bool} (lt : k < 4)
    (eq : ∀ v, a.orient v = spin k (reflect e v)) :
    ∃ c ∈ slots s, HasName s c a := by
  have mark := g.1 a.mark0
  exact ⟨(a.place Model.p₀,k,e),by simp [slots,mark,lt],g,
    by simp [Block.place,Model.p₀,a.symmetry.zero_eq],eq⟩

theorem Eligible.name (g : Eligible s a) :
    ∃ c ∈ slots s, ∃ b, HasName s c b ∧ b.sites = a.sites := by
  obtain ⟨k,e,lt,t⟩ := a.symmetry.frame
  by_cases h : k < 4
  · obtain ⟨c,m,w⟩ := named g h t
    exact ⟨_,m,_,w,rfl⟩
  have neg : ∀ v, a.opposite.orient v = spin (k-4) (reflect e v) := by
    intro v
    change -a.orient v = _
    rw [t,show k = 4+(k-4) from by omega,spin_sum,spin_four,neg_neg]
    congr 2
    omega
  obtain ⟨c,m,w⟩ := named g.reverse (by omega : k-4 < 4) neg
  exact ⟨_,m,_,w,a.opposite_sites⟩

private theorem first_cost (a : Block) : dist (a.place Model.p₀) (a.place Model.p₁) = a.scale := by
  rw [a.lengths,Model.d01,mul_one]

private theorem level_cost (g : Eligible s a) :
    level s (a.place Model.p₀) (a.place Model.p₁) = a.scale :=
  g.2 _ a.mark0 _ a.mark1 (dist_pos.mp ((first_cost a).symm ▸ a.pos))

private theorem no_shorter (ga : Eligible s a) (gd : Eligible s d)
    (start : a.place Model.p₀ = d.place Model.p₀)
    (diff : dist (a.place Model.p₁) (d.place Model.p₁) = |a.scale-d.scale|) :
    a.scale ≤ d.scale := by
  by_contra! bad
  have step := (ultra s).tri (a.place Model.p₀) (d.place Model.p₁) (a.place Model.p₁)
  rw [level_cost ga,start,level_cost gd] at step
  have small := under (gd.1 d.mark1) (ga.1 a.mark1)
  rw [dist_comm,diff,abs_of_pos (sub_pos.mpr bad)] at small
  exact step.not_gt (max_lt bad (by linarith [d.pos]))

theorem HasName.unique {c : NameSlot} (g : HasName s c a) (k : HasName s c d) :
    a.place = d.place := by
  have base := g.2.1.trans k.2.1.symm
  have orient : a.orient = d.orient := funext fun v => (g.2.2 v).trans (k.2.2 v).symm
  have start : a.place Model.p₀ = d.place Model.p₀ := by
    simp [Block.place,Model.p₀,a.symmetry.zero_eq,d.symmetry.zero_eq,base]
  have diff : dist (a.place Model.p₁) (d.place Model.p₁) = |a.scale-d.scale| := by
    rw [Plane.dist_def,Block.place,Block.place]
    simp only [base,orient,add_sub_add_left_eq_sub,← sub_smul,N_smul,d.symmetry.norm]
    have one : N Model.p₁.pt = 1 := by
      simpa [Plane.dist_def,Model.p₀] using (dist_comm Model.p₁ Model.p₀).trans Model.d01
    rw [one,mul_one]
  have scale := le_antisymm (no_shorter g.1 k.1 start diff)
    (no_shorter k.1 g.1 start.symm (by rw [dist_comm,diff,abs_sub_comm]))
  funext x;simp only [Block.place,scale,base,orient]

def readName (s : Finset Plane) (c : NameSlot) : Finset Plane :=
  if h : ∃ a, HasName s c a then h.choose.sites else ∅

def blockPool (s : Finset Plane) : Finset (Finset Plane) := (slots s).image (readName s)

theorem blockPool_card (s : Finset Plane) : (blockPool s).card ≤ 8*s.card :=
  card_image_le.trans_eq (slots_card s)

theorem Eligible.in_pool (g : Eligible s a) : a.sites ∈ blockPool s := by
  obtain ⟨c,m,b,w,eq⟩ := g.name
  refine mem_image.mpr ⟨c,m,?_⟩
  have ex : ∃ a, HasName s c a := ⟨b,w⟩
  rw [readName,dite_eq_left ex,← eq,Block.sites,Block.sites,ex.choose_spec.unique w]

end Oct.Direct

#print axioms Oct.Direct.Eligible.in_pool
#print axioms Oct.Direct.blockPool_card
