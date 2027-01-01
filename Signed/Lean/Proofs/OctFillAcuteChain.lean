import OctFillAngleTip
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



namespace Bend
variable {c : Block}

theorem acute_three (p : Layout s A P) (ma : a∈P) (mb : b∈P) (mc : c∈P)
    (ne : a≠b) (ne' : b≠c) (ab : a.place p₀=b.place p₅) (bc : b.place p₀=c.place p₅)
    (cover : ∀ x∈s, x∈a.sites ∨ x∈b.sites ∨ x∈c.sites) : Outlet s := by
  have first := gap p ma mb ne ab
  have second := gap p mb mc ne' bc
  rcases le_total c.scale a.scale with small|big
  · exact local_route (p.tree.cover.member ma a.mark5) ab bc first second small
      (fun x hx _ => cover _ hx)
  apply local_route (a:=c.opposite) (b:=b.opposite) (c:=a.opposite)
    (by rw [c.opposite_last];exact p.tree.cover.member mc c.mark0)
    (by rw [c.opposite_base,b.opposite_last,bc])
    (by rw [b.opposite_base,a.opposite_last,ab]) (rev second) (rev first) big
  intro x mx _
  rw [a.opposite_sites,b.opposite_sites,c.opposite_sites]
  rcases cover _ mx with h|h|h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  exact .inl h

theorem acute_padding (p : Layout s A P) (ma : a∈P) (mb : b∈P) (mc : c∈P)
    (ne : a≠b) (ne' : b≠c) (ab : a.place p₀=b.place p₅) (bc : b.place p₀=c.place p₅)
    (cover : ∀ x∈s, x∈a.sites ∨ x∈b.sites ∨ x∈c.sites)
    (hd : 0<D) {m : ℕ} (slots : P.length≤m) :
    ∃ t B Q, Layout t B Q ∧ Q.length=m ∧ Padding s t P Q D :=
  fill_to p (acute_three p ma mb mc ne ne' ab bc cover) hd slots

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.acute_padding
