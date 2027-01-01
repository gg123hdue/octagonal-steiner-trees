import BridgeGuardSeam
import BridgeFaces
import OctLatticeConcatenate
/-! Projection of an actual continuous straight edge to a primitive finite chord chain. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Oct.Bridge.Rooted.Guarded
open Oct.Lattice Oct.Marked Oct.Motion
open Oct.Lattice.Wind hiding count
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {A : Motion.Mesh V} {p : V → XY}

variable {d : A.Cycle} {f : Face A.faces} {x y z : A.Pt} {γ : ℝ → A.Pt}

omit [Fintype V] in
theorem edge_diff (h : A.StraightEdge p x y γ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    A.coords p (γ b) - A.coords p (γ a) = (b-a) • (A.coords p y - A.coords p x) := by
  rw [h.line _ ha,h.line _ hb]
  unfold mix
  module

theorem chord_diff (G : Fits A p d) (h : A.StraightEdge p x y γ) {a b : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (fa : γ a ∈ panel A.faces f) (fb : γ b ∈ panel A.faces f) :
    output d (γ b) - output d (γ a) = (b-a) • G.lift f.val (A.coords p y - A.coords p x) := by
  rw [← map_diff G fa fb,edge_diff h ha hb,Wind.Gauge.lift,(G.linear _).2]

theorem chord (G : Fits A p d) (h : A.StraightEdge p x y γ) {a b : ℝ}
    (lo : 0 ≤ a) (hi : b ≤ 1) (inc : a < b)
    (patch : ∀ t ∈ Set.Icc a b, γ t ∈ panel A.faces f) {v : Vec}
    (m : v ∈ segment ℝ (output d (γ a)) (output d (γ b))) :
    ∃ t ∈ Set.Icc a b, output d (γ t) = v := by
  rw [segment_eq_image'] at m
  obtain ⟨s,⟨hs,ks⟩,rfl⟩ := m
  let t := a+s*(b-a)
  have la : a ≤ t := le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr inc.le))
  have lb : t ≤ b := by unfold t; nlinarith
  refine ⟨t,⟨la,lb⟩,?_⟩
  have fa := patch a ⟨le_rfl,inc.le⟩
  have e := chord_diff G h ⟨lo,inc.le.trans hi⟩ ⟨lo.trans inc.le,hi⟩ fa (patch b ⟨inc.le,le_rfl⟩)
  have k := chord_diff G h ⟨lo,inc.le.trans hi⟩ ⟨lo.trans la,lb.trans hi⟩ fa (patch t ⟨la,lb⟩)
  rw [show t-a=s*(b-a) by unfold t;ring,mul_smul,← e] at k
  exact eq_add_of_sub_eq' k

theorem chain (G : Fits A p d) (h : A.StraightEdge p x y γ) {a b : ℝ}
    {L : List (ℝ × ℝ × Face A.faces)} (hL : Split γ a b L) (lo : 0 ≤ a) (hi : b ≤ 1) :
    ∃ E, Wind.Chain (output d (γ a)) (output d (γ b)) E ∧
      ∀ v, Wind.points E v → ∃ t ∈ Set.Icc a b, output d (γ t) = v := by
  induction hL with
  | nil a =>
    refine ⟨[],.nil _,?_⟩
    simp [Wind.points]
  | @cons a b c f L inc patch tail ih =>
    obtain ⟨E,path,cov⟩ := ih (lo.trans inc.le) hi
    refine ⟨(output d (γ a),output d (γ b)) :: E,.cons path,?_⟩
    intro v hv
    rcases points_cons.mp hv with m|m
    · obtain ⟨t,ht,eq⟩ := chord G h lo (tail.le.trans hi) inc patch m
      exact ⟨t,⟨ht.1,ht.2.trans tail.le⟩,eq⟩
    obtain ⟨t,ht,eq⟩ := cov v m
    exact ⟨t,⟨inc.le.trans ht.1,ht.2⟩,eq⟩

/-- Only the first face and direction are retained. The rest of the chain may turn arbitrarily. -/
structure FanPath (d : A.Cycle) (p : V → XY) (x y : A.Pt) (v : Vec) (S : Set A.Pt) where
  next : A.Pt
  face : Face A.faces
  at₀ : x ∈ panel A.faces face
  at₁ : next ∈ panel A.faces face
  starts : Along (A.coords p next - A.coords p x) v
  tail : List Wind.Edge
  linked : Wind.Chain (output d next) (output d y) tail
  initial : ¬Wind.points tail (output d x)
  cover : ∀ z, Wind.points ((output d x,output d next) :: tail) z →
    ∃ b ∈ S, output d b = z

theorem launch (G : Fits A p d) (hp : Positive A.faces (Motion.Mesh.placement p))
    (h : A.StraightEdge p x y γ) {S : Set A.Pt}
    (inS : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ S) (ne : A.coords p y - A.coords p x ≠ 0) :
    Nonempty (FanPath d p x y (A.coords p y - A.coords p x) S) := by
  obtain ⟨L,parts⟩ := Trail.subdivision hp h
  generalize e : (1:ℝ) = stop at parts
  cases parts with
  | nil => exact (one_ne_zero e).elim
  | @cons _ b _ f L inc patch more =>
    subst stop
    obtain ⟨E,path,cov⟩ := chain G h more inc.le le_rfl
    rw [h.finish] at path
    refine ⟨⟨γ b,f,?_,patch _ ⟨inc.le,le_rfl⟩,?_,E,path,?_,?_⟩⟩
    · rw [← h.start]
      exact patch _ ⟨le_rfl,inc.le⟩
    · have k := edge_diff h ⟨le_refl (0:ℝ),zero_le_one⟩ ⟨inc.le,more.le⟩
      rw [h.start,sub_zero] at k
      exact ⟨b,inc,k⟩
    · intro hx
      obtain ⟨t,ht,eq⟩ := cov _ hx
      have k := edge_diff h ⟨le_refl (0:ℝ),zero_le_one⟩ ⟨inc.le.trans ht.1,ht.2⟩
      rw [h.start,sub_zero,injective d eq,sub_self] at k
      exact (smul_ne_zero (inc.trans_le ht.1).ne' ne) k.symm
    intro z hz
    rw [← h.start] at hz
    rcases points_cons.mp hz with hs|hs
    · obtain ⟨t,ht,eq⟩ := chord G h le_rfl more.le inc patch hs
      exact ⟨_,inS t ⟨ht.1,ht.2.trans more.le⟩,eq⟩
    obtain ⟨t,ht,eq⟩ := cov _ hs
    exact ⟨_,inS t ⟨inc.le.trans ht.1,ht.2⟩,eq⟩

variable {S K L : Set A.Pt} {u v : Vec}

def FanPath.all (P : FanPath d p x y u S) :=
  (output d x,output d P.next)::P.tail

def FanPath.append (P : FanPath d p x y u S) (Q : FanPath d p y z v K)
    (avoid : x ∉ K) (a : S ⊆ L) (b : K ⊆ L) : FanPath d p x z u L where
  next := P.next
  face := P.face
  at₀ := P.at₀
  at₁ := P.at₁
  starts := P.starts
  tail := P.tail ++ Q.all
  linked := P.linked.append (.cons Q.linked)
  initial h := by
    rcases points_append.mp h with g|g
    · exact P.initial g
    obtain ⟨w,hw,e⟩ := Q.cover _ g
    exact avoid ((injective d e) ▸ hw)
  cover z hz := by
    change Wind.points (P.all ++ Q.all) z at hz
    rcases points_append.mp hz with h|h
    · obtain ⟨w,hw,e⟩ := P.cover _ h
      exact ⟨w,a hw,e⟩
    obtain ⟨w,hw,e⟩ := Q.cover _ h
    exact ⟨w,b hw,e⟩

theorem FanPath.scale (P : FanPath d p x y u S) (h : Along u v) :
    Nonempty (FanPath d p x y v S) := by
  obtain ⟨a,ha,eq⟩ := P.starts
  obtain ⟨b,hb,e⟩ := h
  exact ⟨⟨P.next,P.face,P.at₀,P.at₁,
    ⟨a*b,mul_pos ha hb,by rw [eq,e,mul_smul]⟩,P.tail,P.linked,P.initial,P.cover⟩⟩

end Oct.Bridge.Rooted.Guarded
