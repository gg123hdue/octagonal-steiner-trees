import BridgeGuardPatch
import BridgeGuardCross
import MarkedCone
import MarkedFirstLabel
/-! Branches of the approximating embedded tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Motion Oct.Marked Oct.Smooth
open Oct.Lattice.Wind (Along)
open scoped Classical

variable {M J V : Type} [DecidableEq V] [Fintype V]
  {T : Topology M J} {τ : Colour ≃ Colour} {A : Motion.Mesh V} {a : Option M ↪ V}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m : Option M} {u v w : Limb M J}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
  {d : A.Cycle} {γ : M ⊕ J → ℝ → A.Pt}


def Branch (γ : M ⊕ J → ℝ → A.Pt) (u : Limb M J) : Set A.Pt :=
  {z | ∃ e ∈ u.all, ∃ s ∈ Set.Icc (0:ℝ) 1, γ e s = z}

def Darts (T : Topology M J) (A : Motion.Mesh V) (p : V → XY)
    (g : Node M J → A.Pt) (γ : M ⊕ J → ℝ → A.Pt) :=
  ∀ e, A.StraightEdge p (g (T.parent e)) (g (some e)) (γ e)

theorem edge_or_node (k : Darts T A p g γ) (b : Track T τ x u)
    {z : A.Pt} (h : z ∈ Branch γ u) :
    (∃ i ∈ u.slots, g i = z) ∨ z = g x ∨
      (∃ f ∈ u.all, ∃ r ∈ Set.Ioo (0:ℝ) 1, γ f r = z) := by
  obtain ⟨f,hf,r,hr,rfl⟩ := h
  have ends (i) (hi : i = some f ∨ i = T.parent f) :
      i ∈ u.slots ∨ i = x := by
    rcases List.mem_cons.mp hf with rfl|q
    · exact (b.link.endpoint hi).imp_left (fun eq => by rw [eq]; exact u.root_mem)
    exact .inl (b.covers q hi)
  rcases hr.1.eq_or_lt with rfl|lo
  · rw [(k f).start]
    rcases ends _ (.inr rfl) with h|h
    · exact .inl ⟨_,h,rfl⟩
    exact .inr (.inl (congrArg _ h))
  rcases hr.2.eq_or_lt with rfl|hi
  · rw [(k f).finish]
    rcases ends _ (.inl rfl) with h|h
    · exact .inl ⟨_,h,rfl⟩
    exact .inr (.inl (congrArg _ h))
  exact .inr (.inr ⟨_,hf,_,⟨lo,hi⟩,rfl⟩)

theorem split_branches (k : Darts T A p g γ) (emb : Embedded T g γ)
    (b : Track T τ x u) (c : Track T τ x v) (nodes : u.slots.Disjoint v.slots)
    (edges : u.all.Disjoint v.all) : Splay (g x) (Branch γ u) (Branch γ v) := by
  intro z a h
  rcases edge_or_node k b a with ⟨i,hi,rfl⟩|eq|⟨e,he,r,hr,rfl⟩
  · rcases edge_or_node k c h with ⟨j,hj,id⟩|eq|⟨f,hf,s,hs,eq⟩
    · exact (nodes hi (emb.nodes id ▸ hj)).elim
    · exact eq
    exact (emb.free f s hs i eq).elim
  · exact eq
  rcases edge_or_node k c h with ⟨j,hj,id⟩|eq|⟨f,hf,s,hs,eq⟩
  · exact (emb.free e r hr j id.symm).elim
  · exact eq
  exact (emb.disjoint e f (fun eq => edges he (eq.symm ▸ hf)) r s hr hs eq.symm).elim

theorem clean_start (k : Darts T A p g γ) (emb : Embedded T g γ)
    (b : Track T τ x u) {i : Node M J} (a : i ∉ u.slots) (ne : i ≠ x) :
    g i ∉ Branch γ u := by
  intro h
  rcases edge_or_node k b h with ⟨j,hj,id⟩|eq|⟨f,hf,r,hr,eq⟩
  · exact a (emb.nodes id ▸ hj)
  · exact ne (emb.nodes eq)
  exact emb.free f r hr i eq

omit [Fintype V] in
theorem reverse_edge {X Y : A.Pt} {δ : ℝ → A.Pt} (h : A.StraightEdge p X Y δ) :
    A.StraightEdge p Y X (Strand.restrict δ 1 0) := by
  have q := Strand.reverse (show Strand A p X Y δ from ⟨h.start,h.finish,h.cont,h.line⟩)
  refine ⟨q.start,q.finish,q.cont,q.line,?_⟩
  intro s hs
  exact h.clear _ ⟨by linarith [hs.2],by linarith [hs.1]⟩

theorem guided (k : Darts T A p g γ) (b : Across T e x y) :
    ∃ δ, A.StraightEdge p (g x) (g y) δ ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ r ∈ Set.Icc (0:ℝ) 1, γ e r = δ s := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,reverse_edge (k e),fun s hs => ⟨_,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩⟩
  exact ⟨_,k e,fun s hs => ⟨s,hs,rfl⟩⟩

theorem exit_path (k : Darts T A p g γ) (emb : Embedded T g γ)
    (h : Fixed T A a p t l g) (live : Live T A p l g) (D : Fits A p d)
    (b : Track T τ x u) (unique : (x :: u.slots).Nodup) (hm : m ∈ u.marks) :
    Nonempty (FanPath d p (g x) (A.atLabel (a m)) ((leaving T x u.key) • ray t (T.colour u.key))
      (Branch γ u)) := by
  have first (x : Node M J) (u : Limb M J) (b : Track T τ x u) :
      Nonempty (FanPath d p (g x) (g u.root) (leaving T x u.key • ray t (T.colour u.key))
        (Branch γ u)) := by
    obtain ⟨δ,s,range⟩ := guided k b.link.rev
    have nz : leaving T x u.key ≠ 0 := by
      intro eq
      have unit := leaving_unit T x u.key
      simp [eq] at unit
    have eq := (h.directed b.link.rev).1
    obtain ⟨P⟩ := launch D live.pos s (S:=Branch γ u) (fun i hi =>
      ⟨_,List.mem_cons_self,range i hi⟩)
      (by rw [eq];exact smul_ne_zero (mul_ne_zero nz (live.full _).ne') (ray_ne_zero _ _))
    exact P.scale ⟨_,live.full _,by rw [eq,smul_smul,mul_comm]⟩
  induction b with
  | tip link =>
    simp only [Limb.marks,List.mem_singleton] at hm
    subst m
    rw [← h.placed]
    exact first _ _ (.tip link)
  | @fork e j u v z link cycle left right il ir =>
    obtain ⟨P⟩ := first _ _ (.fork link cycle left right)
    have no := (List.nodup_cons.mp unique).1
    have good := (List.nodup_cons.mp unique).2
    simp only [Limb.slots,List.mem_cons,List.mem_append] at no good
    simp only [Limb.marks,List.mem_append] at hm
    rcases hm with hm|hm
    · obtain ⟨Q⟩ := il (good.sublist (List.Sublist.cons_cons _ (List.sublist_append_left _ _))) hm
      refine ⟨P.append Q (clean_start k emb left (by tauto) (by tauto)) Set.Subset.rfl ?_⟩
      rintro z ⟨f,hf,H⟩
      exact ⟨f,by simp only [Limb.all,Limb.edges,List.mem_append,List.mem_cons] at hf ⊢;tauto,H⟩
    obtain ⟨Q⟩ := ir (good.sublist (List.Sublist.cons_cons _ (List.sublist_append_right _ _))) hm
    refine ⟨P.append Q (clean_start k emb right (by tauto) (by tauto)) Set.Subset.rfl ?_⟩
    rintro z ⟨f,hf,H⟩
    exact ⟨f,by simp only [Limb.all,Limb.edges,List.mem_append,List.mem_cons] at hf ⊢;tauto,H⟩

end Oct.Bridge.Rooted.Guarded

