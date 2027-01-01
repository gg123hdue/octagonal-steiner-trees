import OctLatticeFreeTips
import OctConstant

/-!
Exact costs and bottleneck levels on actual finite sets, computed before an inclusion into a larger set.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Transfer
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem pull {B : J → J → ℝ} (h : MST.Ultra B) (f : I → J) :
    MST.Ultra (fun x y => B (f x) (f y)) :=
  ⟨fun _ => h.self _,fun _ _ => h.symm _ _,fun _ _ _ => h.tri _ _ _,fun _ _ => h.nonneg _ _⟩

theorem measure {B : J → J → ℝ} (h : MST.Ultra B) {f : I → J}
    (inj : Function.Injective f) (S : Finset I) :
    MST.mass B (S.image f) = MST.mass (fun x y => B (f x) (f y)) S := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨i,_⟩ := ne
  let _ : Nonempty I := ⟨i⟩
  have fix := Function.leftInverse_invFun inj
  have back : (S.image f).image (Function.invFun f) = S := by
    rw [image_image,show Function.invFun f ∘ f = id from funext fix,image_id]
  have reverse := MST.mass_map h (pull h f) (Function.invFun f) (S.image f) (by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [fix a,fix b])
  rw [back] at reverse
  exact le_antisymm (MST.mass_map (pull h f) h f S (fun _ _ _ _ => le_rfl)) reverse

theorem rigid {B C : I → I → ℝ} (b : MST.Ultra B) (c : MST.Ultra C)
    {s : Finset I} (low : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ C x y)
    (eq : MST.mass C s ≤ MST.mass B s) :
    ∀ x ∈ s, ∀ y ∈ s, B x y = C x y := by
  intro x hx y hy
  exact le_antisymm (low _ hx _ hy) (le_of_not_gt fun g =>
    (MST.mass_strict b c low hx hy g).not_ge eq)

theorem monotone {B C : I → I → ℝ} (b : MST.Ultra B) (c : MST.Ultra C)
    {s : Finset I} (low : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ C x y) :
    MST.mass B s ≤ MST.mass C s := by
  simpa using MST.mass_map c b id s low

end Transfer

def Exact (s : Finset Plane) := steiner dist s = alpha * terminalPrice s

theorem bound (s : Finset Plane) : alpha * terminalPrice s ≤ steiner dist s :=
  plane_of_no_least Oct.no_obstruction s

def pick {s : Finset Plane} (ne : s.Nonempty) (x : Plane) : ↥s :=
  if hx : x ∈ s then ⟨x,hx⟩ else ⟨ne.choose,ne.choose_spec⟩

def level (s : Finset Plane) (x y : Plane) :=
  if h : s.Nonempty then
    MST.bottle (planeDist (Subtype.val : ↥s → Plane)) (pick h x) (pick h y)
  else 0

variable {s t : Finset Plane} {x y : Plane}

theorem level_of (s : Finset Plane) (a b : ↥s) :
    level s a.val b.val = MST.bottle (planeDist (Subtype.val : ↥s → Plane)) a b := by
  have h : s.Nonempty := ⟨a.val,a.property⟩
  simp [level,pick,h,a.property,b.property]

theorem ultra (s : Finset Plane) : MST.Ultra (level s) := by
  by_cases h : s.Nonempty
  · rw [show level s = (fun x y => MST.bottle (planeDist (Subtype.val : ↥s → Plane))
      (pick h x) (pick h y)) from funext fun _ => funext fun _ => by simp [level,h]]
    exact Transfer.pull
      (MST.bottle_ultra (d:=planeDist (Subtype.val : ↥s → Plane))
        (fun _ _ => dist_comm _ _)) (pick h)
  exact ⟨fun _ => by simp [level,h],fun _ _ => by simp [level,h],
    fun _ _ _ => by simp [level,h],fun _ _ => by simp [level,h]⟩

theorem price (s : Finset Plane) : MST.mass (level s) s = terminalPrice s := by
  have a := Transfer.measure (ultra s) (f:=(Subtype.val : ↥s → Plane))
    Subtype.val_injective univ
  rw [original_sites] at a
  exact a.trans (congrArg (fun B => MST.mass B univ) (funext fun i => funext fun j =>
    level_of s i j))

theorem under (hx : x ∈ s) (hy : y ∈ s) : level s x y ≤ dist x y := by
  rw [level_of s ⟨x,hx⟩ ⟨y,hy⟩]
  exact MST.bottle_edge (show 0 ≤ dist x y from dist_nonneg)

theorem maximal {B : Plane → Plane → ℝ} (h : MST.Ultra B)
    (hb : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ dist x y) (hx : x ∈ s) (hy : y ∈ s) :
    B x y ≤ level s x y := by
  rw [level_of s ⟨x,hx⟩ ⟨y,hy⟩]
  exact MST.bottle_greatest (Transfer.pull h (Subtype.val : ↥s → Plane))
    (fun i j => hb _ i.property _ j.property) _ _

theorem restrict (inc : s ⊆ t) (hx : x ∈ s) (hy : y ∈ s) :
    level t x y ≤ level s x y :=
  maximal (ultra t) (fun _ ha _ hb => under (inc ha) (inc hb)) hx hy

end Assembly

end
end Oct.Lattice
