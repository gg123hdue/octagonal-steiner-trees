import MotionCover

/-! Two compactness arguments for the triangular regions. No oriented
area or covering-space theorem is needed. A segment to a noncorner
boundary point carries multiplicity at most one back to the interior. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Oct.Motion.Fiber

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {K : Set X} {f : X → Y} {p : Y}

def Simple (K : Set X) (f : X → Y) (p : Y) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f x = p → f y = p → x = y

def Chart (K : Set X) (f : X → Y) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, Set.InjOn f (K ∩ U)

def OpenAt (K : Set X) (f : X → Y) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, f '' (K ∩ U) ∈ 𝓝 (f x)

omit [T2Space X] in
theorem simple_near (hc : IsCompact K) (hf : Continuous f) (hs : Simple K f p)
    (h : ∀ x ∈ K, f x = p → Chart K f x) :
    ∀ᶠ q in 𝓝 p, Simple K f q := by
  by_cases hit : p ∈ f '' K
  case neg =>
    filter_upwards [(hc.image hf).isClosed.isOpen_compl.mem_nhds hit] with q hq x hx _ _ eq
    exact (hq ⟨x,hx,eq⟩).elim
  obtain ⟨x,hx,eq⟩ := hit
  obtain ⟨U,hu,inj⟩ := h x hx eq
  obtain ⟨W,sub,op,xw⟩ := mem_nhds_iff.mp hu
  have out : p ∉ f '' (K ∩ Wᶜ) := by
    rintro ⟨y,⟨hy,yw⟩,e⟩
    exact yw ((hs x hx y hy eq e) ▸ xw)
  filter_upwards [((hc.inter_right op.isClosed_compl).image hf).isClosed.isOpen_compl.mem_nhds out]
    with q hq a ha b hb ea eb
  have inside (z : X) (k : z ∈ K) (e : f z = q) : z ∈ U :=
    sub (Classical.byContradiction fun bad => hq ⟨z,⟨k,bad⟩,e⟩)
  exact inj ⟨ha,inside a ha ea⟩ ⟨hb,inside b hb eb⟩ (ea.trans eb.symm)

omit [T2Space Y] in
theorem double_near (hs : ¬Simple K f p)
    (h : ∀ x ∈ K, f x = p → OpenAt K f x) :
    ∀ᶠ q in 𝓝 p, ¬Simple K f q := by
  unfold Simple at hs
  push Not at hs
  obtain ⟨x,hx,y,hy,e,d,ne⟩ := hs
  obtain ⟨A,B,oa,ob,a,b,sep⟩ := t2_separation ne
  have ha := h _ hx e A (oa.mem_nhds a)
  have hb := h _ hy d B (ob.mem_nhds b)
  rw [e] at ha
  rw [d] at hb
  filter_upwards [ha,hb] with q u v simple
  obtain ⟨X,⟨xk,xa⟩,xe⟩ := u
  obtain ⟨Y,⟨yk,yb⟩,ye⟩ := v
  exact Set.disjoint_left.mp sep xa ((simple X xk Y yk xe ye).symm ▸ yb)

theorem single_along (hc : IsCompact K) (hf : Continuous f) {g : ℝ → Y} (hg : Continuous g)
    (charts : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ K, f x = g t → Chart K f x)
    (op : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ x ∈ K, f x = g t → OpenAt K f x)
    (tip : Simple K f (g 1)) : Simple K f (g 0) := by
  let P := fun s t : ℝ => Simple K f (g s) ↔ Simple K f (g t)
  refine (close_chain P ?_ (fun _ _ _ _ _ a b => a.trans b)).mpr tip
  intro s hs
  by_cases h : Simple K f (g s)
  · filter_upwards [(hg.tendsto s).eventually (simple_near hc hf h (charts _ hs))] with t k _
    exact ⟨fun _ => iff_of_true k h,fun _ => iff_of_true h k⟩
  have lt : s < 1 := lt_of_le_of_ne hs.2 (fun e => h (e.symm ▸ tip))
  filter_upwards [(hg.tendsto s).eventually (double_near h (op _ ⟨hs.1,lt⟩))] with t k _
  exact ⟨fun _ => iff_of_false k h,fun _ => iff_of_false h k⟩

omit [T2Space X] in
theorem image_along (hc : IsCompact K) (hf : Continuous f) {g : ℝ → Y} (hg : Continuous g)
    (op : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ K, f x = g t → OpenAt K f x)
    (base : g 0 ∈ f '' K) : g 1 ∈ f '' K := by
  let P := fun s t : ℝ => g s ∈ f '' K ↔ g t ∈ f '' K
  refine (close_chain P ?_ (fun _ _ _ _ _ a b => a.trans b)).mp base
  intro s hs
  by_cases h : g s ∈ f '' K
  · obtain ⟨x,hx,e⟩ := h
    have near := op _ hs x hx e Set.univ univ_mem
    rw [e,Set.inter_univ] at near
    filter_upwards [(hg.tendsto s).eventually near] with t k _
    have here : g s ∈ f '' K := ⟨x,hx,e⟩
    exact ⟨fun _ => iff_of_true k here,fun _ => iff_of_true here k⟩
  have near : ∀ᶠ t in 𝓝 s, g t ∉ f '' K :=
    (hg.tendsto s).eventually ((hc.image hf).isClosed.isOpen_compl.mem_nhds h)
  filter_upwards [near] with t k _
  exact ⟨fun _ => iff_of_false k h,fun _ => iff_of_false h k⟩

end Oct.Motion.Fiber
