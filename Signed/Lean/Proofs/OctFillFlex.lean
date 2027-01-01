import OctFillPrice

/-! The infinitesimal certificate simultaneously varies all scales and
translates every block. Its feasible rays give exact layouts for small
positive parameters. -/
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
open Metric

variable {h : Velocity}

theorem move_exact (p : Layout s A P) (lock : Anchored h P)
    (act : ∀ b∈P, linear h k b) (fresh : Set.InjOn (move h k) (↑s:Set Plane))
    (step : ∀ x∈s, ∀ y∈s, OpenPair h P a x y k) :
    Incidence (s.image (move h k)) (P.map (driftBlock h k)) := by
  constructor
  · intro y
    constructor
    · intro my
      obtain ⟨x,hx,rfl⟩ := mem_image.mp my
      obtain ⟨b,mb,atB⟩ := (p.tree.cover _).mp hx
      exact ⟨_,List.mem_map_of_mem mb,to_site lock act mb atB⟩
    rintro ⟨b,mb,atB⟩
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mb
    rw [membership lock (act _ mw) mw] at atB
    obtain ⟨u,mu,rfl⟩ := mem_image.mp atB
    exact mem_image_of_mem _ (p.tree.cover.member mw mu)
  · rw [card_image_of_injOn fresh,List.length_map]
    exact p.incidence.rank
  intro x hx y hy
  obtain ⟨x,mx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,my,rfl⟩ := mem_image.mp hy
  obtain ⟨_,fee,_,path⟩ := step _ mx _ my
  exact path.mono (fun _ mb => mb) fee

theorem drawing_bound (h : Velocity) (hd : 0<D)
    (near : ∀ b∈P, NearOne h D b k) :
    hausdorffDist (ink P) (ink (P.map (driftBlock h k))) ≤ D := by
  apply hausdorffDist_le_of_mem_dist hd.le
  · intro x hx
    obtain ⟨b,mb,old⟩ := NearBlocks.ink_cloud.mp hx
    obtain ⟨w,mw,len⟩ := (near _ mb).1 x old
    exact ⟨_,NearBlocks.ink_cloud.mpr ⟨_,List.mem_map_of_mem mb,mw⟩,len⟩
  intro x hx
  obtain ⟨_,mb,old⟩ := NearBlocks.ink_cloud.mp hx
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp mb
  obtain ⟨w,mw,len⟩ := (near _ m).2 x old
  exact ⟨_,NearBlocks.ink_cloud.mpr ⟨_,m,mw⟩,len⟩

theorem opens (p : Layout s A P) (pick : a∈P) (lock : Anchored h P)
    (live : ∀ b∈P, a.place p₅∈b.sites → b=a)
    (pass : Good s P h a) (hd : 0<D) : Tiny (fun e =>
      ∃ Q B, (P.map (driftBlock h e)).Perm Q ∧ Layout (s.image (move h e)) B Q ∧
        Outlet (s.image (move h e)) ∧
        hausdorffDist (↑s:Set Plane) (↑(s.image (move h e)):Set Plane) ≤ D ∧
        hausdorffDist (ink P) (ink Q) ≤ D) := by
  have coarse := gather P.toFinset (fun b e => linear h e b ∧ NearOne h D b e)
    (fun b _ => (linear_steps h b).and (on_tile h hd b))
  have marks := gather s (fun x e => dist x (move h e x) ≤ D) (fun x _ => on_mark h hd x)
  have motion := gather s (fun x e => ∀ y∈s, OpenPair h P a x y e) (by
    intro x hx;apply gather s (fun y e => OpenPair h P a x y e)
    exact fun y hy => routes_move p live lock pass hx hy)
  apply (((coarse.and marks).and motion).and (distinct h s)).imp
  rintro e _ ⟨⟨⟨ready,limit⟩,pairs⟩,fresh⟩
  have act (b : Block) (mb : b∈P) := (ready _ (List.mem_toFinset.mpr mb)).1
  have close := move_exact p lock act fresh pairs
  have hit : driftBlock h e a ∈ P.map (driftBlock h e) := List.mem_map_of_mem pick
  obtain ⟨R,perm,tree,B,q⟩ := close.begin_with hit
  refine ⟨_,_,perm,q,?_,?_,?_⟩
  · apply host (b:=driftBlock h e a) q (perm.mem_iff.mp hit)
    intro x hx miss
    obtain ⟨y,my,rfl⟩ := mem_image.mp hx
    have away : y∉a.sites := fun mark => miss (to_site lock act pick mark)
    have tip := site a (show p₅∈Model.six by simp [Model.six])
    have old := p.tree.cover.member pick tip
    obtain ⟨fee,_,tight,hop⟩ := pairs _ my _ old
    rw [aligned lock (act _ pick) pick p₅ (by simp [Model.six])]
    have high := tight (.inr ⟨rfl,away⟩)
    have ok := hop.lower close.cover (show 0≤fee by
      by_cases eq : y=a.place p₅
      · exact False.elim (away (eq.symm ▸ tip))
      have required {x y : Plane} (r : Route (P.map (driftBlock h e)) fee x y) :
          x=y ∨ 0<fee := by
        induction r with
        | refl => exact .inl rfl
        | @hop _ _ c _ pos _ _ => exact .inr (c.pos.trans_le pos)
        | trans _ _ one two =>
          exact (one.elim (fun j => two.imp_left (j.trans ·)) Or.inr)
      exact ((required hop).resolve_left (fun step => eq (fresh my old step))).le)
    exact ok.trans_lt high
  · apply hausdorffDist_le_of_mem_dist hd.le
    · exact fun x hx => ⟨_,mem_image_of_mem _ (show x∈s from hx),limit _ hx⟩
    intro x hx
    obtain ⟨v,mv,rfl⟩ := mem_image.mp hx
    exact ⟨_,mv,by rw [dist_comm];exact limit _ mv⟩
  have swap : ink R=ink (P.map (driftBlock h e)) := by
    ext x
    rw [NearBlocks.ink_cloud,NearBlocks.ink_cloud]
    simp only [NearBlocks.Cloud,perm.mem_iff]
  rw [swap]
  exact drawing_bound h hd (fun b mb => (ready _ (List.mem_toFinset.mpr mb)).2)

theorem simultaneous {m : ℕ} (p : Layout s A P) (pick : a∈P)
    (live : ∀ b∈P, a.place p₅∈b.sites → b=a)
    (lock : Anchored h P) (pass : Good s P h a) (slots : P.length≤m) : Approx s P m := by
  apply approx_limit p slots
  intro D hd
  obtain ⟨e,he,test⟩ := opens p pick lock live pass hd
  obtain ⟨Q,B,perm,q,tip,one,two⟩ := test _ (half_pos he) (half_lt_self he)
  exact ⟨_,_,_,q,perm.length_eq.symm.trans (List.length_map ..),tip,one,two⟩

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.simultaneous
