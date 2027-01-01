import OctSectors
import OctLatticeGermWeak
import OctLatticeSectorSix
import MotionSpokeGate
import MotionSpokeSector

/-! An interior contact and its own first rod have a connecting
chain on the same side of every line positive on both rays. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Oct.Lattice.Assembly.Sector
open Marked Motion Motion.Spoke
open Bridge.Rooted
open Extremal (dev)
open FixedType.Barrier
open Smooth (G)
open scoped Classical

theorem separator (a b : XY) (nonparallel : det a b ≠ 0) :
    ∃ H : Spoke.Form, 0 < H a ∧ 0 < H b := by
  let H : Spoke.Form :=
    { toFun := fun x => det a b * (det x b + det a x)
      map_add' := by
        intro x y
        simp only [det,Prod.fst_add,Prod.snd_add]
        ring
      map_smul' := by
        intro s x
        simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
        ring }
  have pos := mul_self_pos.mpr nonparallel
  have self (v : XY) : det v v = 0 := by unfold det;ring
  refine ⟨H,?_,?_⟩
  · change 0 < det a b * (det a b + det a a)
    rwa [self,add_zero]
  · change 0 < det a b * (det b b + det a b)
    rwa [self,zero_add]

theorem in_cone {a b x : XY} (k : Cone a b x) {H : Spoke.Form}
    (u : 0 < H a) (v : 0 < H b) : 0 < H x := by
  obtain ⟨s,t,p,q,rfl⟩ := k
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_pos (mul_pos p u) (mul_pos q v)

variable {M J Z : Type} [DecidableEq Z] [Fintype Z] [Fintype M] [Fintype J]
    {T : Motion.Tree M J} {τ : Colour ≃ Colour}
    {e : M ⊕ J} {j : J} {x : Node M J} {m : Option M}
    {u v w : Limb M J} {A : Motion.Mesh Z} {a : Option M ↪ Z}
    {p : Z → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {P Q : Part A M}

variable {H : Spoke.Form} {z : Z}

omit [Fintype Z] in
theorem forward {b c : A.Pt} (k : Spoke.Sight A p b c)
    (hb : 0 < H (vec p z b)) (hc : 0 < H (vec p z c)) :
    Above A p z H b c :=
  Relation.ReflTransGen.single ⟨k,hb,hc.le⟩

omit [Fintype Z] in
theorem along_block (h : Frozen T A a p t l g) (d : separated A p g)
    (f : Component T A a p t l g m x u P) (k : BlockInfo f)
    (i : P.I) (b : Germ.Tight p (A.idx (a m)) (A.idx (a (P.name i))))
    (left : 0 < H (vec p (a m) (g u.root)))
    (contact : 0 < H (p (a (P.name i)) - p (a m))) :
    Spoke.Sight A p (A.atLabel (a m)) (A.atLabel (a (P.name i))) ∧
    Above A p (a m) H (g u.root) (A.atLabel (a (P.name i))) ∧
    Above A p (a m) H (A.atLabel (a (P.name i))) (g u.root) := by
  obtain ⟨L,pos,path⟩ := sector_above f h d k.rigid i
  have lev := b.exact
  rw [Germ.mesh_bott (T:=A)] at lev
  obtain ⟨see,B,_,r,y,s,w,eq⟩ := Germ.weak_above (T:=A) h.valid
    (a m) (a (P.name i)) (g u.root) L b.pos b.arc lev (sector_arm f h) pos path
  have hot : 0 < H (vec p (a m) B) := by
    unfold vec
    rw [eq,show mix s (p (a m)) (A.coords p (g u.root)) - p (a m) =
        s • (A.coords p (g u.root) - p (a m)) by unfold mix; module,
      map_smul,smul_eq_mul]
    exact mul_pos w.1 left
  have last : 0 < H (vec p (a m) (A.atLabel (a (P.name i)))) := by
    rwa [vec,A.at_coords]
  exact ⟨see,(forward (converse r) left hot).trans (forward y hot last),
    (forward (converse y) last hot).trans (forward r hot left)⟩

end Oct.Lattice.Assembly.Sector
