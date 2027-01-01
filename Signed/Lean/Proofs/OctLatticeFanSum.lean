import OctLatticeBudget
import OctLatticeFans
import BridgeAtlas

/-!
Full angular budget of a positively developed polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset Marked Bridge

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {L : Listing D} {M : Mesh r} {i j x : ℕ}

theorem disk_count (d : Polygon D) : count D = D.card+2 := by
  unfold count
  induction d with
  | start h => simp [vertices,h]
  | @ear B a e v _ ha _ sub _ fresh ih =>
    have s : e ⊆ vertices B := sub.trans (in_vertices ha)
    rw [vertices_add,insert_union,union_eq_right.mpr s,card_insert_of_notMem fresh,
      card_insert_of_notMem (new_face fresh e),ih]

theorem Listing.sum (L : Listing D) (f : V → ℕ) :
    (run (fun i => f (L.key i)) 1 (count D)).sum = ∑ x ∈ vertices D, f x := by
  let l := List.range' 1 (count D)
  have valid (i : ℕ) : i ∈ l ↔ ValidKey (count D) i := by
    rw [show l = List.range' 1 (count D) by rfl,List.mem_range'_1,ValidKey]; omega
  have nd : l.Nodup := List.nodup_range' 1
  have hd := nd.map_on (f:=L.key) (fun i hi j hj => L.inj ((valid _).mp hi) ((valid _).mp hj))
  have hs : (l.map L.key).toFinset = vertices D := by
    ext z
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩; exact L.mem j
    intro hz
    exact ⟨_,(valid _).mpr (L.range _ hz),L.atVertex _ hz⟩
  rw [← hs,List.sum_toFinset f hd,List.map_map]
  rfl

omit [DecidableEq V] in
theorem fan_map {W : ℕ → ℕ} {f : V → ℕ} (l : List V) :
    fanWeight W (l.map f) = fanWeight (fun y => W (f y)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [List.map_cons,List.map_cons,fanWeight,fanWeight,← List.map_cons,ih]

def armWidth (M : Mesh r) (i j : ℕ) := width (M.code i j)

theorem sweep_weight {p l : List ℕ} (h : M.star i = p ++ x::l) :
    fanWeight (armWidth M i) (x::l) = sweep (M.code i x) l.length := by
  induction l generalizing p x with
  | nil => rfl
  | cons y l ih =>
    have step : successive (M.star i) x y := ⟨p,l,h⟩
    have rest : M.star i = (p++[x])++y::l := by rw [h]; simp
    rw [fanWeight,ih rest,List.length_cons,sweep,← M.nextRay step]
    rfl

def W (L : Listing D) (M : Mesh r) (x y : V) :=
  armWidth M (L.index x) (L.index y)

theorem Fans.cyclic (S : Fans L p) (reg : Regular D p)
    (he : M.star = S.starAt) {a b c : V} (h : Left D p a b c) :
    successive (M.star (L.index a)) (L.index b) (L.index c) := by
  have ha := (reg.side h).src
  have hs := S.star _ (L.range _ ha)
  rw [L.atVertex _ ha] at hs
  rw [he]
  exact ((hs.face b c).mpr h).map L.index

theorem cycle_stride {x y z : ℕ} (a : successive (M.star x) y z)
    (b : successive (M.star y) z x) :
    M.code y z = (M.code x y + 2)%6 := by
  have ha := M.reverse (i:=x) (j:=y) (Consec.first a)
  have hb := M.nextRay b
  have hn := M.range y z
  unfold reverseSide at ha
  omega

theorem width_sum (a : ℕ) (ha : a < 6) :
    width a + width ((a+2)%6) + width (((a+2)%6+2)%6) = 4 := by
  have e : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Fans.fee (S : Fans L p) (reg : Regular D p)
    (he : M.star = S.starAt) (a b c : V) (h : Left D p a b c) :
    W L M a b + W L M b c + W L M c a = 4 := by
  have ha := S.cyclic reg he h
  have hb := S.cyclic reg he h.rotate
  have hc := S.cyclic reg he h.rotate.rotate
  unfold W armWidth
  rw [cycle_stride hb hc,cycle_stride ha hb]
  exact width_sum _ (M.range _ _)

theorem Fans.budget {t : ℝ} {k : ℕ} (S : Fans L p) (d : Polygon D) (reg : Regular D p)
    (G : Bridge.Geometry r t k) (size : G.M.m = count D) (he : G.M.star = S.starAt) :
    (run G.fan 1 G.M.m).sum ≤ 4*(G.M.m-2) := by
  let l (x : V) := S.rays (L.index x)
  let F (x : V) := fanWeight (W L G.M x) (l x)
  have hs (x : V) (hx : x ∈ vertices D) : Star D p x (l x) := by
    have h := S.star _ (L.range _ hx)
    rw [L.atVertex _ hx] at h
    exact h
  have atFan (i : ℕ) (hi : ValidKey (count D) i) : F (L.key i) = G.fan i := by
    unfold F W l
    rw [L.atKey _ hi,← fan_map (W:=armWidth G.M i) (f:=L.index)]
    change fanWeight (armWidth G.M i) (S.starAt i) = G.fan i
    have shape := G.shape i hi.1 (hi.2.trans_eq size.symm)
    rw [← he,shape]
    have u := sweep_weight (p:=[]) (x:=nextAt G.M.m i)
      (l:=G.middle i++[prevAt G.M.m i]) shape
    rw [List.length_append,List.length_singleton] at u
    exact u
  have e : run G.fan 1 (count D) = run (fun i => F (L.key i)) 1 (count D) := by
    apply run_congr
    intro j lo hi
    exact (atFan j ⟨lo,by omega⟩).symm
  rw [size,e,L.sum F,show count D-2 = D.card by have h := disk_count d; omega]
  exact total_weight_le reg (S.fee reg he) l hs

end
end Oct.Lattice
