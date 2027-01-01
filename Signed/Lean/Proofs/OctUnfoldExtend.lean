import OctUnfoldArc

/-! Extend from a specified lift without changing any earlier branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

def Inside (T : Complex V) (p : V → Plane) (x y : Plane) :=
  (∀ t ∈ Set.Icc (0:ℝ) 1, line x y t ∈ region T p) ∧
  (∀ t ∈ Set.Ico (0:ℝ) 1, ∀ v ∈ vertices T, line x y t ≠ p v)

theorem start (g : TriMesh T) (emb : Embedded T p) (h : x ∈ region T p) :
    ∃ D a, Sheet T D ∧ At T p D x a := by
  obtain ⟨A,hA,q⟩ := region_cover h
  obtain ⟨C,d,eq⟩ := g.start hA
  obtain ⟨b,hb,e⟩ := copy_support (a:=C) (t:=carrier T p x)
    (by rw [eq]; exact emb.carrier_sub hA q)
  exact ⟨_,_,d,h,e,C,mem_singleton_self _,hb⟩

theorem extend (g : TriMesh T) (emb : Embedded T p) (s : Sheet T D)
    (h : At T p D x a) (go : Inside T p x y) :
    ∃ B b, D ⊆ B ∧ Sheet T B ∧ At T p B y b ∧ Run T p B x a y b := by
  let C : Face T → Set ℝ := fun i => line x y ⁻¹' (hull p i.val)
  have hc : ∀ i, IsClosed (C i) :=
    fun i => (closed_hull _ _).preimage (continuous_line x y)
  have cv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, t ∈ C j := by
    intro t ht
    obtain ⟨u,hu,w⟩ := region_cover (go.1 t ht)
    exact ⟨⟨u,hu⟩,w⟩
  let Q := fun t : ℝ => ∃ B b, D ⊆ B ∧ Sheet T B ∧ At T p B (line x y t) b ∧
    Run T p B x a (line x y t) b
  have h0 : Q 0 := by
    obtain ⟨A,ha,sub⟩ := h.panel
    simp only [Q,line_zero]
    exact ⟨D,a,Subset.refl _,s,h,.tile ha sub sub⟩
  have h1 : Q 1 := by
    apply across_interval C hc cv Q h0
    rintro t u ht hu hm i j k ⟨D',b,old,s',atb,prev⟩
    have tt : t ∈ Set.Ico (0:ℝ) 1 := ⟨ht,hu.trans_le hm⟩
    have tu : u ∈ Set.Icc (0:ℝ) 1 := ⟨ht.trans hu.le,hm⟩
    obtain ⟨A,ha,sub⟩ := atb.panel
    have big := carrier_large atb.region (go.2 t tt)
    obtain ⟨B,inc,sb,m,hb,src,bb⟩ := s'.follow g ha sub
      (by rw [atb.below];exact big) i.property (by rw [atb.below];exact emb.carrier_sub i.property j)
    obtain ⟨c,sc,hc⟩ := copy_support (a:=m) (t:=carrier T p (line x y u))
      (by rw [src];exact emb.carrier_sub i.property k)
    exact ⟨B,c,old.trans inc,sb,⟨go.1 u tu,hc,m,hb,sc⟩,
      .paste (prev.mono inc) (.tile hb bb sc) (atb.mono inc) (total_add x y ht hu)⟩
  simpa only [Q,line_one] using h1

end Oct.Unfold

#print axioms Oct.Unfold.extend
