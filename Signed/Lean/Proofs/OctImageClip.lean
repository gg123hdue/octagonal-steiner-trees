import OctAllImages

/-! A decomposition into two closed pieces touching at one point
preserves connectedness on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

private theorem pair (conn : IsPreconnected (U ∪ W))
    (cu : IsClosed U) (cw : IsClosed W) (joint : U ∩ W = {v})
    {X Y : Set Plane} (cx : IsClosed X) (cy : IsClosed Y)
    (cover : U ⊆ X ∪ Y) (atv : v ∈ X) (hx : (U ∩ X).Nonempty) (hy : (U ∩ Y).Nonempty) :
    (U ∩ (X ∩ Y)).Nonempty := by
  have sub : U ∪ W ⊆ (X ∪ W) ∪ (Y ∩ U) := by
    rintro z (h|h)
    · rcases cover h with a|a
      · exact .inl (.inl a)
      · exact .inr ⟨a,h⟩
    exact .inl (.inr h)
  obtain ⟨x,l,r⟩ := hx
  obtain ⟨y,g,h⟩ := hy
  obtain ⟨z,_,a,b,m⟩ := isPreconnected_closed_iff.mp conn _ _
    (cx.union cw) (cy.inter cu) sub ⟨x,.inl l,.inl r⟩ ⟨y,.inl g,h,g⟩
  refine ⟨z,m,?_,b⟩
  rcases a with a|a
  · exact a
  have vm : z ∈ U ∩ W := ⟨m,a⟩
  rw [joint,Set.mem_singleton_iff] at vm
  exact vm.symm ▸ atv

theorem piece_conn (conn : IsPreconnected (U ∪ W))
    (cu : IsClosed U) (cw : IsClosed W) (joint : U ∩ W = {v}) : IsConnected U := by
  have atv : v ∈ U ∩ W := by rw [joint];simp
  refine ⟨⟨v,atv.1⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro X Y cx cy cover hx hy
  rcases cover atv.1 with a|a
  · exact pair conn cu cw joint cx cy cover a hx hy
  rw [Set.inter_comm X Y]
  exact pair conn cu cw joint cy cx (by rw [Set.union_comm];exact cover) a hy hx

end Oct.Images

#print axioms Oct.Images.piece_conn
