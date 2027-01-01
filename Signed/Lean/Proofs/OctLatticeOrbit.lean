import OctLatticeRim
import BridgeTurn

/-!
The order of an oriented tree follows from the order of its local tripods.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge.Rooted Marked

def Around (a b c : ℕ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

variable {M J : Type} [Fintype M] [Fintype J] {T : Topology M J}
    {τ : Motion.Colour ≃ Motion.Colour} {x y : Limb M J}
    {rank : Option M → ℕ} {a : Option M}

/-- One orientation test for three arms issuing from a junction.
A limb can be viewed from either end of the cut edge. -/
def TripodOrder (T : Topology M J) (τ : Motion.Colour ≃ Motion.Colour)
    (rank : Option M → ℕ) : Prop :=
  ∀ (e : M ⊕ J) (j : J) (u v w : Limb M J),
    Glued T τ (.fork e j u v) w →
    ∀ a ∈ w.marks, ∀ b ∈ u.marks, ∀ c ∈ v.marks, Around (rank a) (rank b) (rank c)

theorem swap_glue (q : Glued T τ x y) : Glued T τ y x := by
  classical
  refine ⟨q.same.symm,q.right,q.left,?_,List.perm_append_comm.trans q.marks⟩
  apply List.Perm.trans _ q.edges
  apply List.perm_iff_count.mpr
  intro z
  simp only [Limb.full,Limb.all,q.same,List.count_append,List.count_cons]
  omega

theorem limb_sorted (h : TripodOrder T τ rank) (lo : ∀ i, 1 ≤ rank i) (ha : rank a = 1)
    (q : Glued T τ x y) (mem : a ∈ y.marks) :
    x.marks.Pairwise (fun i j => rank i < rank j) := by
  induction x generalizing y with
  | tip => simp [Limb.marks]
  | fork e j u v ih ig =>
    rw [Limb.marks,List.pairwise_append]
    refine ⟨ih q.shift_left (by simp [Limb.marks,mem]),
      ig q.shift_right (by simp [Limb.marks,mem]),?_⟩
    intro b hb c hc
    have ord := h e j u v y q a mem b hb c hc
    unfold Around at ord
    have := lo c
    omega

theorem glue_sorted (h : TripodOrder T τ rank) (lo : ∀ i, 1 ≤ rank i)
    (inj : Function.Injective rank) (ha : rank a = 1)
    (q : Glued T τ x y) (head : ∃ l, x.marks++y.marks = a::l) :
    (x.marks++y.marks).Pairwise (fun i j => rank i < rank j) := by
  induction x generalizing y with
  | tip e b =>
    obtain ⟨l,hl⟩ := head
    have eq : b = a := (List.cons.inj hl).1
    subst b
    have nd := q.marks.nodup_iff.mpr (Finset.nodup_toList _)
    change (a::y.marks).Nodup at nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,limb_sorted h lo ha (swap_glue q) (by simp [Limb.marks])⟩
    intro i hi
    have ne : rank a ≠ rank i := fun r => (List.nodup_cons.mp nd).1 ((inj r).symm ▸ hi)
    have := lo i
    omega
  | fork e j u v ih _ =>
    rw [Limb.marks,List.append_assoc] at head ⊢
    exact ih q.shift_left head

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p) (home : Option M ≃ Label D)

def serial (i : Option M) := U.listing.index (home i).val

omit [Fintype M] in
theorem serial_injective : Function.Injective (serial U home) := by
  intro i j h
  unfold serial at h
  apply home.injective
  apply Subtype.ext
  rw [← U.listing.atVertex _ (home i).property,← U.listing.atVertex _ (home j).property,h]

theorem numbered (q : Glued T τ x y) :
    ((x.marks++y.marks).map (serial U home)).Perm (List.range' 1 (count D)) := by
  have nd := q.marks.nodup_iff.mpr (Finset.nodup_toList _)
  apply (List.perm_ext_iff_of_nodup (nd.map (serial_injective U home))
    (List.nodup_range' 1)).mpr
  intro i
  rw [List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨z,_,rfl⟩
    have he := U.listing.range _ (home z).property
    exact ⟨he.1,by unfold serial; have := he.2; omega⟩
  · rintro ⟨lo,hi⟩
    refine ⟨home.symm (U.listing.name i),q.marks.mem_iff.mpr (by simp),?_⟩
    rw [serial,home.apply_symm_apply]
    exact U.listing.atKey i ⟨lo,by omega⟩

theorem leaf_order (q : Glued T τ x y) (h : TripodOrder T τ (serial U home))
    (head : ∃ l, x.marks++y.marks = a::l) (first : U.rim.key 1 = home a) :
    (x.marks++y.marks).map home = Bridge.run U.rim.key 1 U.rim.m := by
  have low (i : Option M) : 1 ≤ serial U home i :=
    (U.listing.range _ (home i).property).1
  have ha : serial U home a = 1 := by
    rw [serial,← first]
    exact U.listing.atKey _ (firstKey U.listing.many)
  have sorted : ((x.marks++y.marks).map (serial U home)).Pairwise (· < ·) :=
    List.pairwise_map.mpr (glue_sorted h low (serial_injective U home) ha q head)
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (lt_asymm a b).elim)
    sorted (List.pairwise_lt_range' 1) (numbered U home q)
  change _ = (List.range' 1 (count D)).map U.listing.name
  rw [← eq,List.map_map]
  apply List.map_congr_left
  intro i _
  exact (U.listing.inverse (home i).property).symm

end
end Oct.Lattice
