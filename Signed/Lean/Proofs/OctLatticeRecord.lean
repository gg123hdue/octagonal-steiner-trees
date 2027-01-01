import OctLatticeSpectrum
import Mathlib.Algebra.Order.Group.Multiset

/-!
Every ordinary terminal MST has the same multiset, with five occurrences per model scale.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

/-- Record the oriented edge list of a terminal tree. As in MST.TreeCost each
step attaches one new terminal to an earlier terminal. -/
inductive Record : Finset Plane → List (Plane × Plane) → Prop
  | nil : Record ∅ []
  | point (x : Plane) : Record {x} []
  | edge {s : Finset Plane} {x y : Plane} {E : List (Plane × Plane)}
      (old : Record s E) (fresh : x ∉ s) (attached : y ∈ s) :
      Record (insert x s) ((x,y)::E)

def edgeLengths (E : List (Plane × Plane)) : Multiset ℝ :=
  ↑(E.map (fun e => dist e.1 e.2))

open MST
variable {s l r : Finset Plane} {v : Plane} {E : List (Plane × Plane)}
    {w : ℝ} {A B : Matrix} {P : List Block}

theorem unpack (t : TreeCost dist s w) :
    ∃ E, Record s E ∧ weight dist E = w := by
  induction t with
  | nil => exact ⟨[],.nil,weight_nil _⟩
  | point x => exact ⟨[],.point x,weight_nil _⟩
  | edge _ h k ih =>
    obtain ⟨E,p,eq⟩ := ih
    exact ⟨_,p.edge h k,by rw [weight_cons,eq]⟩

theorem mst_exists (s : Finset Plane) : ∃ E, Record s E ∧ weight dist E = terminalPrice s :=
  unpack (terminal_minimum s).1

namespace Record

theorem tree (t : Record s E) : TreeCost dist s (weight dist E) := by
  induction t with
  | nil => rw [weight_nil]; exact .nil
  | point => rw [weight_nil]; exact .point _
  | edge _ h k ih => rw [weight_cons]; exact ih.edge h k

theorem lower (t : Record s E) (h : Ultra B)
    (light : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ dist x y) :
    mass B s ≤ weight dist E := by

  induction t with
  | nil => simp [weight_nil]
  | point => simp [weight_nil]
  | @edge s x y L _ _ hy ih =>
    have k : s ⊆ insert x s := subset_insert _ _
    rw [mass_insert h,weight_cons]
    exact add_le_add ((fee_le B hy x).trans (light _ (mem_insert_self x s) _ (k hy)))
      (ih (fun _ hu _ hv => light _ (k hu) _ (k hv)))

theorem tight (t : Record s E) (h : Ultra B)
    (light : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ dist x y)
    (eq : mass B s = weight dist E) :
    edgeLengths E = Spectrum.lengths B s := by
  induction t with
  | nil => simp [edgeLengths]
  | point => simp [edgeLengths]
  | @edge s x y L old fresh hy ih =>
    have k : s ⊆ insert x s := subset_insert _ _
    have sub (u : Plane) (hu : u ∈ s) (v : Plane) (hv : v ∈ s) :
        B u v ≤ dist u v := light _ (k hu) _ (k hv)
    have a := old.lower h sub
    have b := (fee_le B hy x).trans (light _ (mem_insert_self x s) _ (k hy))
    rw [mass_insert h,weight_cons] at eq
    have paid : fee B s x = dist x y := by linarith only [a,b,eq]
    have tail : mass B s = weight dist L := by linarith only [paid,eq]
    have pos : dist x y ≠ 0 := (dist_pos.mpr (show x ≠ y by rintro rfl;contradiction)).ne'
    rw [Spectrum.step h,paid,← ih sub tail,Spectrum.charge,ite_eq_right pos]
    simp [edgeLengths]

theorem mst (t : Record s E) (opt : weight dist E = terminalPrice s) :
    edgeLengths E = Spectrum.lengths (level s) s :=
  t.tight (ultra s) (fun _ hx _ hy => under hx hy) ((price s).trans opt.symm)

end Record

theorem Divide.spectrum (d : Divide s l r v) (h : Compatible l r v) :
    Spectrum.lengths (level s) s =
      Spectrum.lengths (level l) l + Spectrum.lengths (level r) r := by
  have k := Spectrum.split (ultra s) d.both.1 d.both.2 (d.cross h)
  rwa [d.cover,Spectrum.compare (ultra s) (ultra l) (d.project h),
    Spectrum.compare (ultra s) (ultra r) (d.flip.project h.flip)] at k

theorem Block.spectrum (b : Block) :
    Spectrum.lengths (level b.sites) b.sites = (5 : ℕ) • ({b.scale} : Multiset ℝ) := by
  have ne : b.sites.Nonempty := card_pos.mp (by rw [b.card];decide)
  have k (x : Plane) (hx : x ∈ b.sites) (y : Plane) (hy : y ∈ b.sites) (n : x ≠ y) :
      level b.sites x y = b.scale := by
    rw [b.level_eq _ hx _ hy,Block.threshold,ite_eq_right n]
  rw [Spectrum.uniform (ultra _) ne k,b.card,Spectrum.charge,ite_eq_right b.pos.ne']

theorem Layout.spectrum (h : Layout s A P) :
    Spectrum.lengths (level s) s = (5 : ℕ) • (↑(P.map Block.scale) : Multiset ℝ) := by
  induction h with
  | one b => simpa using b.spectrum
  | join d g t test a b =>
    rw [d.spectrum (d.valid g.tracks t.tracks test),a,b,List.map_append,← Multiset.coe_add,
      smul_add]

theorem Layout.mst (h : Layout s A P) (tree : Record s E)
    (opt : weight dist E = terminalPrice s) :
    edgeLengths E = (5 : ℕ) • (↑(P.map Block.scale) : Multiset ℝ) :=
  (tree.mst opt).trans h.spectrum

theorem Built.divisibility (h : Built s) (tree : Record s E)
    (opt : weight dist E = terminalPrice s) (a : ℝ) :
    5 ∣ (edgeLengths E).count a := by
  obtain ⟨_,_,g⟩ := h
  rw [g.mst tree opt,Multiset.count_nsmul]
  exact dvd_mul_right _ _

end Assembly

end
end Oct.Lattice
