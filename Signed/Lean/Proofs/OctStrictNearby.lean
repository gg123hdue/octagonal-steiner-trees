import OctStrictFees
import OctStrictShape

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice Oct.Marked Oct.Motion.PlaneLift Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s t : Finset Plane} {K L : Net}

variable {O E a : Plane} {P Q : V} {ε : ℝ} {F : V → ℝ}

/-- Symmetric test costs forget precisely the direction and order of
the edges. Indicator costs detect the multiplicity of each pair. -/
def Presents (K W : Net) : Prop :=
  ∀ d : Plane → Plane → ℝ, (∀ x y, d x y = d y x) → weight d W = weight d K

def Shifts (ε : ℝ) (e f : Plane × Plane) : Prop :=
  dist f.1 e.1 < ε ∧ dist f.2 e.2 < ε

/-- One may resolve an old vertex by a short link. -/
inductive Nearby (ε : ℝ) (K : Net) : Net → Prop
  | move {W L} : Presents K W → List.Forall₂ (Shifts ε) W L → Nearby ε K L
  | resolve {W L x} : Presents K W → x ∈ nodes K →
      List.Forall₂ (Shifts ε) ((x,x)::W) L → Nearby ε K L

def cost (F : V → ℝ) (x y : Plane) : ℝ := F (x.pt-y.pt)

theorem symmetric (h : StrictCost F) (x y : Plane) : cost F x y = cost F y x := by
  rw [cost,cost,← h.sym (x.pt-y.pt),neg_sub]

def LocalMin (s : Finset Plane) (K : Net) (F : V → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ L, Nearby ε K L → Network s L →
    weight dist L = weight dist K → weight (cost F) K ≤ weight (cost F) L

private theorem follow {ι : Type} (L : List ι) (g h : ι → Plane × Plane)
    (close : ∀ i, Shifts ε (g i) (h i)) : List.Forall₂ (Shifts ε) (L.map g) (L.map h) := by
  induction L with
  | nil => exact .nil
  | cons i L ih => exact .cons (close i) ih

theorem beyond_near (o : O ∈ nodes K) (a E : Plane)
    (he : 0 < ε) (hp : N P < ε) (hq : N Q < ε) :
    Nearby ε K (beyond O E a (addAt O P) (addAt E Q) K) := by
  have x : dist (addAt O P) O < ε := by simpa [addAt,Plane.dist_def] using hp
  have y : dist (addAt E Q) E < ε := by simpa [addAt,Plane.dist_def] using hq
  let T := ports O E a (addAt O P) (addAt E Q) (fun _ => True)
  have small (i j : Plane) : dist (T i j) i < ε := by
    unfold T ports
    split
    · rename_i hi
      rw [hi.1]
      exact x
    split
    · rename_i hi
      rw [hi.1]
      exact y
    rwa [dist_self]
  refine .resolve (W:=K) (fun _ _ => rfl) o (.cons ⟨x,by simpa using he⟩ ?_)
  have h := follow K id (fun e => (T e.1 e.2,T e.2 e.1)) (ε:=ε)
    (fun e => ⟨small _ _,small _ _⟩)
  rw [List.map_id] at h
  exact h

open Oct.Arbor Oct.Arbor.Skeleton Oct.Motion
variable {M J : Type} [Fintype M] [Fintype J] {u : Skeleton M J}
  {f : Option M → Plane} {p : Tree.Node M J → Plane}

theorem sides_near (ord : Ordered u K f p) (ep : 0 < ε)
    (m : J → V) (small : ∀ j, N (m j) < ε) :
    Nearby ε K (u.sides (perturbed (coords p) m)) := by
  have old : Presents K (u.sides (coords p)) := by
    intro d sym
    simpa [weight,sides,coords,Function.comp_def] using ord.cost sym
  have close (i : Tree.Node M J) :
      dist (Plane.mk (perturbed (coords p) m i)) (Plane.mk (coords p i)) < ε := by
    rw [Plane.dist_def]
    simp only [perturbed,add_sub_cancel_left]
    rcases i with _|(_|j)
    · simpa using ep
    · simpa [off] using ep
    exact small j
  refine .move old ?_
  unfold sides
  apply follow
  intro i
  exact ⟨close _,close _⟩

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.beyond_near
#print axioms Oct.Direct.Tie.sides_near
