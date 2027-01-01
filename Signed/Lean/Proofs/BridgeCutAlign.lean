import BridgeClip
import MarkedGauge
/-! Choose the exact original lifts of all cut marks, including the new root. A change within a zero-distance class preserves all beam data. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

variable {P : Part A M}
open Finset

namespace Part

def pin (P : Part A M) (m : Option M) : Option P.I → Option M
  | none => m
  | some i => P.name i

def align (P : Part A M) (m : Option M) (g : Node M J → A.Pt) :
    Node P.I P.K → A.Pt
  | none => g (leaf m)
  | some (.inl i) => g (leaf (P.name i))
  | some (.inr j) => P.site (joint j)

theorem pin_image (P : Part A M) (m : Option M) :
    univ.image (P.pin m) = insert m P.names := by
  ext i
  simp only [mem_image,mem_univ,true_and,mem_insert,names]
  constructor
  · rintro ⟨_|j,k⟩
    · exact .inl k.symm
    · exact .inr ⟨j,k⟩
  · rintro (rfl|⟨j,k⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some j,k⟩

theorem align_leaf (P : Part A M) (m : Option M) (g : Node M J → A.Pt) (i : Option P.I) :
    P.align m g (leaf i) = g (leaf (P.pin m i)) := by cases i <;> rfl

end Part

theorem Front.pin_injective (h : Front T A a p t l g x u P) (away : m ∉ u.owners) :
    Function.Injective (P.pin m) := by
  rintro (_|i) (_|k) eq
  · rfl
  · exact (away ((show P.name k = m from eq.symm) ▸ h.belongs (P.has k))).elim
  · exact (away ((show P.name i = m from eq) ▸ h.belongs (P.has i))).elim
  · exact congrArg some (h.distinct eq)

theorem Front.align_eq (h : Front T A a p t l g x u P) (touch : touches A p g m x)
    (i : Node P.I P.K) : A.oct p (P.site i) (P.align m g i) = 0 := by
  rcases i with _|i|j
  · rw [h.origin];exact touch
  · exact h.ends i
  · exact (A.polygon.travel _).refl _

theorem same_chart {x y : A.Pt} (eq : A.oct p x y = 0) :
    A.coords p x = A.coords p y := by
  have b := (A.polygon.joined (dev p) x y).chord.trans_eq eq
  exact congrArg Plane.pt (dist_eq_zero.mp (b.antisymm dist_nonneg))

theorem travel_zero_move {X : Type} {d : X → X → ℝ} (k : Travel d)
    {x y u v : X} (a : d x u = 0) (b : d y v = 0) : d u v = d x y := by
  have i := k.tri u x v
  have j := k.tri x y v
  have m := k.tri x u y
  have n := k.tri u v y
  rw [k.sym u x] at i
  rw [k.sym v y] at n
  linarith only [i,j,m,n,a,b]

theorem Beam.shift {x y u v : A.Pt} {s : ℝ} {c : Colour} {r : ℝ}
    (k : Beam A p t x y s c r) (a : A.oct p x u = 0) (b : A.oct p y v = 0) :
    Beam A p t u v s c r := by
  have g := A.polygon.solid (dev p)
  have eq : A.rho 0 p u v = A.rho 0 p x y :=
    travel_zero_move g.test (g.test_zero a) (g.test_zero b)
  unfold Beam
  rw [←same_chart a,←same_chart b,eq]
  exact k

theorem Front.aligned (h : Front T A a p t l g x u P) (touch : touches A p g m x) :
    Beams P.tree A p t (P.align m g) P.len :=
  fun e => (h.arms e).shift (h.align_eq touch _) (h.align_eq touch _)

theorem Beam.charge {x y : A.Pt} {s : ℝ} {c : Colour} {r : ℝ}
    (k : Beam A p t x y s c r) (lo : 0 ≤ t) (hi : t ≤ 1) (unit : s*s=1) :
    A.oct p x y = r := by
  obtain ⟨_,_,path⟩ := A.rho_attains 0 p x y
  have tight := k.2.2
  rw [Rounded.G_sub_comm] at tight
  have route := transfer_route (π:=A.coords p) Plane.mk N (fun _ _ => rfl)
    (by simp [N]) N_smul path tight
  have eq : A.oct p x y = N (A.coords p x - A.coords p y) :=
    route.bound.antisymm (A.polygon.joined _ x y).chord
  have ab : |s| = 1 := by nlinarith [sq_abs s,abs_nonneg s]
  rw [eq,N_sub_comm,k.2.1,N_smul,Motion.ray_unit lo hi,abs_mul,abs_of_nonneg k.1,ab,
    mul_one,one_mul]

end Oct.Bridge.Rooted
