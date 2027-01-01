import OctDirectFullShape
import OctLatticeSimilarity
import BridgeNative

/-! A rigid drawing in a normalized motion frame recovers the original marked
sites and all unoriented edges with their multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Marked Oct.Arbor Oct.Lattice Oct.Lattice.Assembly Oct.Bridge.Rooted Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)

theorem unoriented_weight {K L : Net} (pm : (K.map Bridge.segment).Perm (L.map Bridge.segment))
    (d : Plane → Plane → ℝ) (sym : ∀ x y, d x y = d y x) : weight d K = weight d L := by
  let bill (S : Plane × Plane → Prop) :=
    if k : ∃ e, Bridge.segment e = S then d k.choose.1 k.choose.2 else 0
  have edge (e : Plane × Plane) : bill (Bridge.segment e) = d e.1 e.2 := by
    have ok : ∃ u, Bridge.segment u = Bridge.segment e := ⟨e,rfl⟩
    unfold bill
    rw [dite_eq_left ok]
    rcases (Bridge.segment_iff _ _).mp ok.choose_spec with eq|eq
    · rw [eq]
    rw [eq]
    exact sym _ _
  simpa only [weight,List.map_map,Function.comp_def,edge] using (pm.map bill).sum_eq

variable {M J : Type} [Fintype M] [Fintype J]
    {t : Skeleton M J} {f : Option M → Plane} {p : Motion.Tree.Node M J → Plane}
    {K : Net} {H : V → V} {c : ℝ}

theorem restore_rods (R : Motion.Tree M J) (m : Move H) (pos : 0 < c)
    (rig : Rigid R (fun i => c • H ((p i).pt - (p none).pt))) :
    ∃ b : Block, b.scale = c⁻¹ ∧ b.sites = univ.image (fun i => p (leaf i)) ∧
      ((R.net p).map Bridge.segment).Perm (b.rods.map Bridge.segment) := by
  let z := fun i => c • ((p i).pt - (p none).pt)
  have model : Rigid R z := by
    obtain ⟨a,F,k,proof⟩ := rig
    refine ⟨a,_,k.comp m,?_⟩
    simp only [z,m.scalar]
    exact proof
  obtain ⟨b,scale,sites,edges⟩ := restore model (p none).pt (inv_pos.mpr pos)
  have recover : restored z (p none).pt c⁻¹ = p := by
    funext i
    apply Plane.ext
    simp only [restored,z,inv_smul_smul₀ pos.ne',add_sub_cancel]
  rw [recover] at sites edges
  exact ⟨b,scale,sites,edges⟩

theorem rigid_rods (ord : Ordered t K f p) (R : Motion.Tree M J) (r : R.outgoing = t.out)
    (m : Move H) (pos : 0 < c) (rig : Rigid R (fun i => c • H ((p i).pt - (p none).pt))) :
    ∃ b : Block, b.sites = univ.image f ∧
      ∀ d : Plane → Plane → ℝ, (∀ x y, d x y = d y x) → weight d K = weight d b.rods := by
  obtain ⟨b,_,sites,lines⟩ := restore_rods R m pos rig
  have leaves : (fun i => p (leaf i)) = f := by
    funext i
    have k := ord.marks i
    cases i <;> exact k
  rw [leaves] at sites
  refine ⟨b,sites,?_⟩
  intro d sym
  refine Eq.trans ?_ (unoriented_weight lines d sym)
  rw [← ord.cost sym]
  simpa only [weight,Motion.Tree.net,List.map_map,Function.comp_def,Motion.Tree.parent,
    r,Skeleton.parent] using (show
      (∑ e, d (p (R.parent e)) (p (some e))) = weight d (R.net p) by
      simp [weight,Motion.Tree.net,Function.comp_def])

end Oct.Direct

#print axioms Oct.Direct.unoriented_weight
#print axioms Oct.Direct.restore_rods
#print axioms Oct.Direct.rigid_rods
