import OctChampion
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset


open Oct.Motion
variable {V : Type} [DecidableEq V] [Fintype V] {D : Complex V}
    {s : Finset (Label D)} {o : Label D} {x : V → Vec} {m j k : ℕ} {R : ℝ}

namespace Numbering
abbrev Rest (ho : o ∈ s) := {i : ↥s // i ≠ ⟨o,ho⟩}
abbrev Extra (s : Finset (Label D)) := {i : Label D // i ∉ s}

def order (ho : o ∈ s) : Labels (Rest ho) (Extra s) ≃ Label D :=
  (Equiv.sumCongr (Equiv.optionSubtypeNe (⟨o,ho⟩ : ↥s)) (Equiv.refl (Extra s))).trans
    (Equiv.sumCompl (fun i : Label D => i ∈ s))

omit [Fintype V] in
theorem original (ho : o ∈ s) : order ho (.inl none) = o := rfl

omit [Fintype V] in
theorem numbered (ho : o ∈ s) : (marked (Rest ho) (Extra s)).image (order ho) = s := by
  unfold marked
  rw [image_image]
  ext i
  constructor
  · intro hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact (Equiv.optionSubtypeNe (⟨o,ho⟩ : ↥s) a).property
  · intro hi
    obtain ⟨a,e⟩ := (Equiv.optionSubtypeNe (⟨o,ho⟩ : ↥s)).surjective (⟨i,hi⟩ : ↥s)
    exact mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val e⟩

def forget (u : vertices D=univ) : Label D ≃ V where
  toFun := Subtype.val
  invFun i := ⟨i,by rw [u];simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
private theorem transfer {M K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype K] (T : Mesh (Labels M K))
    (b : Labels M K ≃ Label D) (f : Label D → Label T.faces)
    (q : Labels M K → Vec) (e : ∀ i, f (b i) = T.idx i)
    (orig : b (.inl none) = o) (n : (marked M K).image b = s)
    (c : Champion m j k R T.faces (s.image f) (f o) q) :
    Champion m j k R T.faces (Index.tags T) (T.idx (.inl none)) q := by
  have st := congrArg (Finset.image f) n
  rw [image_image,show f ∘ b = T.idx from funext e] at st
  rw [Index.tags,st,← e,orig]
  exact c

theorem make (w : Champion m j k R D s o x) :
    ∃ (T : Mesh (Labels (Rest w.root) (Extra s))) (q : Labels (Rest w.root) (Extra s) → Vec),
    Champion m j k R T.faces (Index.tags T) (T.idx (.inl none)) q := by
  let a := ((order w.root).trans (forget w.allV)).symm
  obtain ⟨B,g,h,c⟩ := w.reindex a
  let T := Mesh.mk B c.poly (fun i => by rw [c.allV]; simp)
  have e (i : Labels (Rest w.root) (Extra s)) : g.label (order w.root i)=T.idx i := by
    apply Subtype.ext
    change g.toW (order w.root i).val=i
    rw [h]
    exact a.apply_symm_apply _
  exact ⟨T,x ∘ a.symm,transfer T (order w.root) g.label _ e
    (original w.root) (numbered w.root) c⟩

theorem push {M K : Type} [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
    (w : Champion m j k R D s o x)
    (z : Labels M K ≃ Label D) (zr : z (.inl none)=o)
    (zs : (marked M K).image z = s) :
    ∃ (T : Mesh (Labels M K)) (q : Labels M K → Vec),
    Champion m j k R T.faces (Index.tags T) (T.idx (.inl none)) q := by
  let a := (z.trans (forget w.allV)).symm
  obtain ⟨B,g,h,c⟩ := w.reindex a
  let T := Mesh.mk B c.poly (fun i => by rw [c.allV]; simp)
  have e (i : Labels M K) : g.label (z i)=T.idx i := by
    apply Subtype.ext
    change g.toW (z i).val=i
    rw [h]
    exact a.apply_symm_apply _
  exact ⟨T,x ∘ a.symm,transfer T z g.label _ e zr zs c⟩

abbrev ListAt (m k : ℕ) := Labels (Fin (m-1)) (Fin (k-m))

theorem canonical (w : Champion m j k R D s o x) :
    ∃ (T : Mesh (ListAt m k)) (q : ListAt m k → Vec),
    Champion m j k R T.faces (Index.tags T) (T.idx (.inl none)) q := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe (⟨o,w.root⟩ : ↥s))
  change Fintype.card (Option (Rest w.root)) = _ at h
  rw [Fintype.card_option,Fintype.card_coe,w.count] at h
  have u := Fintype.card_congr ((order w.root).trans (forget w.allV))
  rw [Motion.label_count,w.labels] at u
  let b := (Fintype.equivFinOfCardEq (show Fintype.card (Rest w.root)=m-1 by omega)).symm
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Extra s)=k-m by omega)).symm
  let p := Equiv.optionCongr b
  let f := Equiv.sumCongr p e
  have marks : (marked (Fin (m-1)) (Fin (k-m))).image f =
      marked (Rest w.root) (Extra s) := by
    unfold marked
    rw [image_image]
    have z : f ∘ Sum.inl = Sum.inl ∘ p := rfl
    rw [z,← image_image,image_univ_of_surjective p.surjective]
  refine push w (f.trans (order w.root)) ?_ ?_
  · exact original w.root
  · change (marked _ _).image ((order w.root) ∘ f) = s
    rw [← image_image,marks,numbered]

end Numbering

end Oct.Extremal
