import BridgeOrient
/-! Exclusion of adjacent crossed and trivalent local stars by a common explicit deformation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

/-- Actual Euclidean chart positions and the five moving rods. For h=0
the southeast target is the old neighbour Q itself. -/
def part (o a b z p q : V) : ℝ :=
  N (a-p) + N (b-q) + N (q-p) + N (p-o) + N (z-q)

def place (o : V) (f : V → V) (p : V) := o+f p

theorem part_chart (o : V) {f : V → V} (m : Move f) (a b z p q : V) :
    part o (place o f a) (place o f b) (place o f z) (place o f p) (place o f q) =
    part 0 a b z p q := by
  have norm (v w : V) : N (place o f v-place o f w)=N (v-w) := by
    rw [place,place,add_sub_add_left_eq_sub,←m.sub,m.norm]
  rw [part,part,norm,norm,norm,norm]
  rw [place,add_sub_cancel_left,m.norm,sub_zero]

def fixed (o a b z y : V) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ p q : V, N (p-o)<ε → N (q-y)<ε →
    part o a b z o y ≤ part o a b z p q

theorem fixed_impossible (o : V) {f : V → V} (m : Move f)
    {e a b h : ℝ} (he : 0<e) (ha : 0<a) (hb : 0<b) (hh : 0≤h) :
    ¬ fixed o (place o f (0,a)) (place o f (e,b))
        (place o f (e+h*u,-h*u)) (place o f (e,0)) := by
  rintro ⟨ε,hε,stable⟩
  obtain ⟨δ,d,lt,_,_,_,strict⟩ := lower_cost he ha hb hh (half_pos hε)
  have near : r*δ<ε := by nlinarith [r_hi]
  have hd : N (δ,δ)=r*δ := by
    simp only [N,abs_of_pos d,min_self,max_self,q];ring
  have left : N (place o f (δ,δ)-o) < ε := by
    rw [place,add_sub_cancel_left,m.norm,hd]
    exact near
  have right : N (place o f (e-δ,δ)-place o f (e,0)) < ε := by
    rw [place,place,add_sub_add_left_eq_sub,←m.sub,m.norm]
    have eq : ((e-δ,δ):V)-(e,0)=(-δ,δ) := by ext <;> simp
    rw [eq,show N (-δ,δ)=N (δ,δ) by simp [N],hd]
    exact near
  have same (d : ℝ) :
      part o (place o f (0,a)) (place o f (e,b)) (place o f (e+h*u,-h*u))
        (place o f (d,d)) (place o f (e-d,d)) = expense e a b h d := by
    rw [part_chart o m,part,sub_zero]
    rfl
  have base := same 0
  rw [show ((0,0):V)=0 from rfl,show place o f 0=o by rw [place,motion_zero m,add_zero],
      sub_zero] at base
  have q := stable _ _ left right
  rw [same,base] at q
  exact not_le.mpr strict q

def Triad (D : Set Code) : Prop := ∃ b, ∀ c : Code, c∈D ↔ c.1=b
def Quad (t : ℝ) (D : Set Code) : Prop :=
  ∃ a, IsPure t a ∧ ∀ c : Code, c∈D ↔ c.2=a ∨ c.2=2
def Kind (t : ℝ) (D : Set Code) := Triad D ∨ Quad t D

theorem Star.quad {ι : Type*} [Fintype ι] {t : ℝ} {d : ι → Code}
    (S : Star t d) (many : 4≤Fintype.card ι) : Quad t (Set.range d) := by
  obtain ⟨a,p,e,he⟩ : ∃ a, IsPure t a ∧ Rectangle d a := by
    rcases (S.classify many).2 with ⟨h,g⟩|⟨h,g⟩
    · exact ⟨0,.inl ⟨h,rfl⟩,g⟩
    · exact ⟨1,.inr ⟨h,rfl⟩,g⟩
  refine ⟨a,p,?_⟩
  rintro ⟨b,c⟩
  constructor
  · rintro ⟨i,eq⟩
    rw [←eq,he,rect]
    split <;> simp
  · intro h
    change c=a ∨ c=2 at h
    rcases h with rfl|rfl
    · exact ⟨e.symm (b,false),by rw [he,Equiv.apply_symm_apply];rfl⟩
    · exact ⟨e.symm (b,true),by rw [he,Equiv.apply_symm_apply];rfl⟩

theorem Kind.no_wall {t : ℝ} (h₀ : 0≤t) (h₁ : t≤1)
    {C : Set Code} (s : Kind t C) {n : V}
    (w : ∀ c∈C,0≤dot n (axis t c)) : n=0 := by
  rcases s with ⟨b,h⟩|⟨a,p,h⟩
  · exact tripod_no_wall (b:=b) h₀ h₁ (fun i => w (b,i) ((h (b,i)).mpr rfl))
  · exact cross_no_wall p (fun b i q => w (b,i) ((h (b,i)).mpr q))

def reverse (c : Code) : Code := (!c.1,c.2)
def along (t : ℝ) (o : V) (c : Code) (e : ℝ) := o+e • axis t c

/-- A local necessary condition. The first joint may be resolved by
separating the connecting arm and any other selected arm. At a tripod
neighbour all three arms move with its centre. At a cross neighbour,
resolve a selected pair there as well and put the third target exactly
at the old centre (h=0). All exterior ends are kept fixed. -/
def Neighbour (t : ℝ) (C D : Set Code) (k : Code) : Prop :=
  ∃ (o : V) (e : ℝ), 0<e ∧
    ∀ p∈C, p≠k → ∀ v∈D, v≠reverse k → ∀ z : Code, z≠v → z≠reverse k →
    (z∈D ∨ Quad t D) →
    ∃ a b h : ℝ, 0<a ∧ 0<b ∧ 0≤h ∧ (Quad t D → h=0) ∧
      fixed o (along t o p a) (along t (along t o k e) v b)
        (along t (along t o k e) z h) (along t o k e)

theorem no_neighbour {t : ℝ} {C D : Set Code} {k : Code}
    (hc : Quad t C) (hd : Kind t D)
    (hk : k∈C) (hk' : reverse k∈D) : ¬Neighbour t C D k := by
  rintro ⟨o,e,he,opt⟩
  obtain ⟨a,pure,arms⟩ := hc
  obtain ⟨j,z,f,arm,ji,zi,zj,m,ce,no,se⟩ := chart pure ((arms k).mp hk) k.1
  let v : Code := (!k.1,j)
  let s : Code := (!k.1,z)
  have other : v∈D ∧ (s∈D ∨ Quad t D) := by
    rcases hd with ⟨b,h⟩|⟨w,hw,h⟩
    · have e' := (h (reverse k)).mp hk'
      exact ⟨(h v).mpr e',.inl ((h s).mpr e')⟩
    · have same : w=a := by
        rcases pure with ⟨p,rfl⟩|⟨p,rfl⟩ <;> rcases hw with ⟨q,rfl⟩|⟨q,rfl⟩ <;>
            first | rfl | exact False.elim (by linarith)
      subst w
      exact ⟨(h v).mpr arm,.inr ⟨a,pure,h⟩⟩
  obtain ⟨x,y,h,hx,hy,hh,_,fix⟩ := opt v ((arms v).mpr arm)
    (fun eq => ji (congrArg Prod.snd eq)) v other.1
    (fun eq => ji (congrArg Prod.snd eq)) s
    (fun eq => zj (congrArg Prod.snd eq)) (fun eq => zi (congrArg Prod.snd eq)) other.2
  have ax : place o f (0,x)=along t o v x := by
    rw [show ((0,x):V)=x • ((0,1):V) by ext <;> simp,place,motion_scale m,no];rfl
  have ay : place o f (e,y)=along t (along t o k e) v y := by
    rw [show ((e,y):V)=e • ((1,0):V) + y • ((0,1):V) by ext <;> simp,
      place,motion_plus m,motion_scale m,motion_scale m,ce,no,← add_assoc];rfl
  have az : place o f (e+h*u,-h*u)=along t (along t o k e) s h := by
    rw [show ((e+h*u,-h*u):V)=e • ((1,0):V) + h • ((u,-u):V) by ext <;> simp,
      place,motion_plus m,motion_scale m,motion_scale m,ce,se,← add_assoc];rfl
  have ac : place o f (e,0)=along t o k e := by
    rw [show ((e,0):V)=e • ((1,0):V) by ext <;> simp,place,motion_scale m,ce];rfl
  apply fixed_impossible o m he hx hy hh
  rw [ax,ay,az,ac];exact fix

end Oct.Bridge.Collapse
