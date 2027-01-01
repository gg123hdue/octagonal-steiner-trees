import OctAssign
import OctNumbers
import MarkedRadius
/-! Interface between the compact extremum and the motion rank theorem. -/
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

open Oct.Motion Oct.Lattice Numbering
abbrev ShapeAt (m k : ℕ) := Layout (Fin (m-1)) (Fin (m-2)) (Fin (k-m))

def Clear {V : Type} [DecidableEq V] (D : Complex V) (s : Finset (Label D)) (x : V → Vec) :=
  ∀ ⦃i : Label D⦄ ⦃l u : Finset (Label D)⦄, Split s i l u →
    cost D s x < cost D l x + cost D u x

/-- The missing geometric input here is the existence of a trivalent minimum
with straight open arms and a common signed frame. The rank conclusions,
including purity and absence of free labels, are not inputs. -/
def Selects (m k j : ℕ) : Prop :=
  ∀ (T : Mesh (ListAt m k)) (q : ListAt m k → Vec),
    Positive T.faces (dev q) → q (.inl none)=0 → cost T.faces (Index.tags T) q=1 →
    Clear T.faces (Index.tags T) q →
    kappa j < alpha * charge T.faces (Index.tags T) j q →
    ∃ (z : ShapeAt m k) (f : Vec → Vec),
      Move f ∧ z.p=f ∘ q ∧ (∑ i, z.l i)=1 ∧ Nonempty (z.Regular T)

variable {m k j : ℕ} {R : ℝ}
theorem Minimal.radius (a : Minimal m j R k) : RadiusBound m j R k := by
  intro D s x h v e c b
  exact marked_radius h v (rail_rounded j) a.ratio.1 c.le ((bad_iff a.large).mpr b)
    (a.nosmall (size_full e))

structure Sharp (j : ℕ) (R : ℝ) (T U : Mesh (ListAt m m)) (z : ShapeAt m m)
    (l : ℝ) : Prop where
  maximum : MarkedPeak m j m R T z.p
  drawn : Nonempty (z.Regular T)
  length : (∑ i,z.l i) = 1
  pure : z.s=0 ∨ z.s=1
  side : 0 < l
  cells : U.Equilateral j z.p l
  levels : ∀ i a, i ≠ a → bottle (T.delta j z.p) i a = l
  edges : ∀ i a, i ≠ a → U.shares i a → T.delta j z.p i a = l

  positive : Positive U.faces (Mesh.placement z.p)
  forward : ∃ F : T.Pt → U.Pt, (∀ i, F (T.atLabel i) = U.atLabel i) ∧
          (∀ x, U.coords z.p (F x) = T.coords z.p x) ∧
          (∀ x y, U.oct z.p (F x) (F y) ≤ T.oct z.p x y)

theorem make_sharp (a : Minimal m j R k) (c : Selects m k j) :
    k=m ∧ ∃ (T U : Mesh (ListAt m m)) (z : ShapeAt m m) (l : ℝ), Sharp j R T U z l := by
  obtain ⟨D,s,o,x,p⟩ := RadiusBound.exists_peak (Minimal.radius a) a
  obtain ⟨T,q,w⟩ := canonical p.champion
  have clear : Clear T.faces (Index.tags T) q := fun _ _ _ h => w.uncut a (Minimal.radius a) h
  obtain ⟨z,f,hf,ez,el,⟨r⟩⟩ :=
    c T q w.pos w.origin w.unit clear (a.squeeze.trans w.strict)
  have w' : MarkedPeak m j k R T z.p := by rw [ez]; exact w.move hf
  obtain ⟨e,pure,_,U,l,lt,d,bott,side,pU,F⟩ := w'.rank a.toScale r el
  subst k
  exact ⟨rfl,T,U,z,l,⟨w',⟨r⟩,el,pure,lt,d,bott,side,pU,F⟩⟩

def Inputs (m : ℕ) :=
  ∀ {k j : ℕ} {R : ℝ}, Minimal m j R k → Selects m k j

theorem unit_sequence (l : Least m) (g : Inputs m) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ j in atTop, Minimal m j R m ∧
      ∃ (T U : Mesh (ListAt m m)) (z : ShapeAt m m) (u : ℝ), Sharp j R T U z u := by
  obtain ⟨r,hr,ev⟩ := l.sequence
  refine ⟨r,hr,?_⟩
  filter_upwards [ev] with n a
  obtain ⟨k,h⟩ := a
  obtain ⟨rfl,p⟩ := make_sharp h (g h)
  exact ⟨h,p⟩

variable {T U : Mesh (ListAt m m)} {z : ShapeAt m m} {l : ℝ}

theorem Sharp.all_marks (u : Sharp j R T U z l) : Index.tags T = univ := by
  have w := u.maximum
  unfold MarkedPeak at w
  apply eq_of_subset_of_card_le (subset_univ _)
  simp only [card_univ,Label,Fintype.card_coe,w.allV,w.count,w.labels,le_refl]

theorem Sharp.price (u : Sharp j R T U z l) :
    charge T.faces (Index.tags T) j z.p = ((m:ℝ)-1)*l := by
  rw [Index.price_eq,MST.price]
  have sym : ∀ i a, T.delta j z.p i a = T.delta j z.p a i := fun i a =>
    (T.reaches j z.p (T.atLabel i) (T.atLabel a)).comm
  have ct : (marked (Fin (m-1)) (Fin (m-m))).card=m := by
    rw [marked,card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_option]
    exact u.maximum.size
  have ne : (marked (Fin (m-1)) (Fin (m-m))).Nonempty := by
    exact ⟨Sum.inl none,mem_image_of_mem Sum.inl (mem_univ _)⟩
  rw [mass_of_level (bottle_ultra sym) ne (fun i _ a _ h => u.levels i a h),ct]

theorem Sharp.gap (u : Sharp j R T U z l) :
    R < alpha * (((m:ℝ)-1)*l) := by
  rw [← u.price]
  exact Champion.strict u.maximum

end Oct.Extremal
