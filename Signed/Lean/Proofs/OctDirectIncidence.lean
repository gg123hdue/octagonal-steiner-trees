import OctDirectBare

/-! Accounting for changing all or some endpoints at two adjacent
vertices. A changed edge is charged only at one end. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

variable {O E a b : Plane}

def fee (x : Plane) (f : Plane → ℝ) (i j : Plane) : ℝ :=
  if i=x then f j else if j=x then f i else 0

theorem fee_list (x : Plane) (f : Plane → ℝ) (K : Net) :
    weight (fee x f) K = ((through x K).map (fun e => f (other x e))).sum := by
  induction K with
  | nil => rfl
  | cons e K ih =>
    rw [weight_cons,ih]
    obtain ⟨i,j⟩ := e
    by_cases p : i = x
    · simp [fee,through,inc,other,p]
    by_cases q : j = x
    · simp [fee,through,inc,other,p,Ne.symm p,q]
    simp [fee,through,inc,other,p,Ne.symm p,q,Ne.symm q]

theorem Live.fee_total (h : Live s K) (x : Plane) (f : Plane → ℝ) :
    weight (fee x f) K = ∑ i ∈ neighbours K x, f i := by
  have nz : (through x K).Nodup := h.nodup.filter _
  have inj : Set.InjOn (other x) (↑(through x K).toFinset) := by
    apply Finset.injOn_of_card_image_eq
    rw [List.toFinset_card_of_nodup nz]
    exact h.degree _
  rw [fee_list,neighbours,sum_image inj,List.sum_toFinset _ nz]

def linkMap (g : Plane → Plane → Plane) (K : Net) :=
  K.map (fun e => (g e.1 e.2, g e.2 e.1))

theorem map_network (net : Network s K)
    {g : Plane → Plane → Plane} {base : Plane → Plane} (fix : ∀ x ∈ s, base x = x)
    (links : ∀ i j, Linked L (base i) (g i j)) :
    Network s (L ++ linkMap g K) := by
  intro x hx y hy P hp
  have join (i j) : P (base i) ↔ P (g i j) :=
    links i j P (fun e he => hp _ (List.mem_append.mpr (.inl he)))
  rw [← fix x hx,← fix y hy]
  apply net x hx y hy (fun i => P (base i))
  intro e he
  have main : P (g e.1 e.2) ↔ P (g e.2 e.1) :=
    hp (g e.1 e.2,g e.2 e.1) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,he,rfl⟩)))
  exact (join _ _).trans (main.trans (join _ _).symm)

theorem map_fee {d : Plane → Plane → ℝ} {g : Plane → Plane → Plane} {r t : Plane → ℝ}
    (h : ∀ e ∈ K, d (g e.1 e.2) (g e.2 e.1) =
        d e.1 e.2 + fee O r e.1 e.2 + fee E t e.1 e.2) :
    weight d (linkMap g K) = weight d K + weight (fee O r) K + weight (fee E t) K := by
  induction K with
  | nil => simp [linkMap,weight]
  | cons e K ih =>
    simp only [linkMap,List.map_cons,weight_cons] at ih ⊢
    rw [h _ List.mem_cons_self,ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))]
    ring

/-- Split off the pair a,E at O, and attach the arms selected
by B, together with the O arm, at the new position q of E. -/
def ports (O E a p q : Plane) (B : Plane → Prop) (i j : Plane) :=
  if i=O ∧ (j=a ∨ j=E) then p else
    if i=E ∧ (j=O ∨ B j) then q else i

theorem Live.bill (h : Live s K) (d : Plane → Plane → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (oe : E ∈ neighbours K O) (aa : a ∈ (neighbours K O).erase E)
    (p q : Plane) (B : Plane → Prop) :
    weight d (linkMap (ports O E a p q B) K) =
      weight d K + (d a p-d a O) + (d q p-d E O) +
        ∑ i ∈ (neighbours K E).erase O, if B i then d i q-d i E else 0 := by
  obtain ⟨ae,ha⟩ := mem_erase.mp aa
  have ne : E ≠ O := fun eq => h.noLoop O (eq ▸ oe)
  let r (i : Plane) := (if i=a then d a p-d a O else 0) + (if i=E then d q p-d E O else 0)
  let t (i : Plane) := if i=O then 0 else if B i then d i q-d i E else 0
  have lift (e) (he : e ∈ K) :
      d (ports O E a p q B e.1 e.2) (ports O E a p q B e.2 e.1) =
        d e.1 e.2 + fee O r e.1 e.2 + fee E t e.1 e.2 := by
    obtain ⟨i,j⟩ := e
    have ij : i ≠ j := h.distinct he
    have core (x : Plane) : x=O ∨ x=E ∨ (x≠O ∧ x≠E) := by tauto
    rcases core i with hi|hi|⟨i1,i2⟩ <;> rcases core j with hj|hj|⟨j1,j2⟩ <;>
      subst_vars <;> try contradiction
    all_goals
      simp only [ports,fee,r,t]
      grind
  rw [map_fee lift,h.fee_total,h.fee_total]
  simp only [r,t,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left ha,ite_eq_left oe]
  rw [← Finset.sum_erase_add _ _ (neighbour_symm oe)]
  simp only [ite_true,add_zero,add_assoc]
  congr 1
  congr 1
  congr 1
  exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1

end Oct.Direct
