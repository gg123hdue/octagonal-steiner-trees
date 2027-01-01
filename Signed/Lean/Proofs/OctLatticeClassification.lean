import OctLatticeCriterion
import OctLatticeStack

/-!
The irreducible assertion is equivalent to classification. Its consequences include the full MST spectrum and size criteria.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s l r : Finset Plane} {v : Plane}

theorem Exact.small (e : Exact s) (small : s.card ≤ 10) : Uncut s := by
  by_contra cut
  obtain ⟨l,r,_,d,_,a,b⟩ := decomposition e cut
  have i := a.many d.left
  have j := b.many d.right
  have m := d.sizes
  omega

theorem Single.uncut (h : Single s) : Uncut s := by
  obtain ⟨b,rfl⟩ := h
  exact b.exact_cost.small (by rw [b.card];decide)

theorem Uncut.strict (u : Uncut s) (d : Divide s l r v) :
    steiner dist s < steiner dist l + steiner dist r := by
  let f := (Subtype.val : ↥s → Plane)
  let i : ↥s := ⟨v,d.lc d.both.1⟩
  let L := univ.filter (fun x : ↥s => x.val ∈ l)
  let R := univ.filter (fun x : ↥s => x.val ∈ r)
  have sub {t : Finset Plane} (k : t ⊆ s) :
      (univ.filter (fun x : ↥s => x.val ∈ t)).image f = t := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hz).2
    intro h
    exact mem_image.mpr ⟨⟨x,k h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have a : L.image f = l := sub d.lc
  have b : R.image f = r := sub d.rc
  have inj : Function.Injective f := Subtype.val_injective

  have split : Extremal.Split univ i L R := by
    constructor
    · rw [insert_eq_of_mem (mem_univ i)]
      apply image_injective inj
      rw [image_union,a,b,d.cover]
      exact (original_sites s).symm
    · apply image_injective inj
      rw [image_inter _ _ inj,image_singleton,a,b,d.joint]
    · rw [← card_image_of_injective L inj,a]
      exact d.left
    · rw [← card_image_of_injective R inj,b]
      exact d.right
  have h := u split
  rw [original_sites] at h
  rw [← a,← b]
  exact h

theorem Divide.equal (d : Divide s l r v) (h : Compatible l r v)
    (a : Exact l) (b : Exact r) :
    steiner dist s = steiner dist l + steiner dist r := by
  have e := d.sufficient h a b
  unfold Exact at e a b
  rw [e,d.cost h,mul_add,a,b]

theorem Built.single (h : Built s) (u : Uncut s) : Single s := by
  obtain ⟨_,_,g⟩ := h
  cases g with
  | one b => exact ⟨b,rfl⟩
  | join d l r test =>
    have eq := d.equal (d.valid l.tracks r.tracks test) l.equality r.equality
    exact ((u.strict d).ne eq).elim

theorem single_iff : Single s ↔ Built s ∧ Uncut s :=
  ⟨fun h => ⟨h.built,h.uncut⟩,fun h => h.1.single h.2⟩

/-- The remaining statement is logically equivalent to full planar classification. -/
theorem irreducible_iff :
    Atomic ↔ ∀ t : Finset Plane, 2 ≤ t.card → (Exact t ↔ Built t) :=
  ⟨fun atom _ two => atom.characterization two,fun h _ two e u =>
    ((h _ two).mp e).single u⟩

theorem Atomic.sizes_iff (atom : Atomic) (m : ℕ) :
    (∃ s : Finset Plane, 2 ≤ s.card ∧ Exact s ∧ s.card = m) ↔
      ∃ n : ℕ, 0 < n ∧ m = 5*n + 1 := by
  constructor
  · rintro ⟨s,h,e,rfl⟩
    exact (atom.build h e).count
  rintro ⟨n,p,rfl⟩
  obtain ⟨s,g,q⟩ := sizes n p
  exact ⟨s,by omega,g.sufficient,q⟩

def Permitted (U : Multiset ℝ) :=
  U ≠ 0 ∧ (∀ t ∈ U, 0 < t) ∧ ∀ t ∈ U, 5 ∣ U.count t

def Occurs (U : Multiset ℝ) :=
  ∃ (s : Finset Plane) (E : List (Plane × Plane)), 2 ≤ s.card ∧ Exact s ∧
    Record s E ∧ weight dist E = terminalPrice s ∧ edgeLengths E = U

theorem Permitted.occurs {U : Multiset ℝ} (h : Permitted U) : Occurs U := by
  obtain ⟨s,two,e,_,all⟩ := realize U h.1 h.2.1 h.2.2
  obtain ⟨E,p,v⟩ := mst_exists s
  exact ⟨s,E,two,e,p,v,all E p v⟩

theorem Atomic.spectrum_iff (atom : Atomic) (U : Multiset ℝ) :
    Occurs U ↔ Permitted U := by
  refine ⟨?_,Permitted.occurs⟩
  rintro ⟨s,E,two,e,p,v,rfl⟩
  have h := atom.build two e
  refine ⟨?_,?_,fun x _ => h.divisibility p v x⟩

  · obtain ⟨_,P,g⟩ := h
    have k := g.size.1
    rw [g.mst p v]
    intro z
    have c := congrArg Multiset.card z
    rw [Multiset.card_nsmul,Multiset.card_zero] at c
    change 5 * (P.map Block.scale).length = 0 at c
    rw [List.length_map] at c
    omega
  obtain ⟨_,P,g⟩ := h
  intro t ht
  rw [g.mst p v,Multiset.mem_nsmul_of_ne_zero (by decide : (5:ℕ) ≠ 0)] at ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ht)
  exact b.pos

end Assembly

end
end Oct.Lattice
