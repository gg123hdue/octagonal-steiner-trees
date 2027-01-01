import MotionPlane

/-! The subtype formulation of terminal price is exactly the minimum of
the ordinary finite tree costs on the supplied set of plane points. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Finset
open scoped Classical
namespace Oct.Motion.PlaneLift

theorem tree_image {A B : Type} [DecidableEq A] [DecidableEq B]
    {s : Finset A} {d : A → A → ℝ} {e : B → B → ℝ} {w : ℝ}
    (h : TreeCost d s w) (f : A → B) (inj : Set.InjOn f ↑s)
    (iso : ∀ x ∈ s, ∀ y ∈ s, e (f x) (f y) = d x y) :
    TreeCost e (s.image f) w := by
  induction h with
  | nil => rw [image_empty]; exact .nil
  | point x => rw [image_singleton]; exact .point _
  | @edge b x y w _ fresh hy ih =>
    have sub : b ⊆ insert x b := subset_insert _ _
    have hx := mem_insert_self x b
    have lift := ih (inj.mono (show (↑b : Set A) ⊆ ↑(insert x b) from sub))
      (fun u hu v hv => iso u (sub hu) v (sub hv))
    rw [image_insert,← iso x hx y (sub hy)]
    refine lift.edge ?_ (mem_image_of_mem _ hy)
    rintro hit
    obtain ⟨a,ha,eq⟩ := mem_image.mp hit
    exact fresh ((inj (sub ha) hx eq) ▸ ha)

theorem terminal_minimum (s : Finset Plane) :
    IsLeast {w | TreeCost dist s w} (terminalPrice s) := by
  let d := planeDist (Subtype.val : ↥s → Plane)
  have nn (x y : ↥s) : 0 ≤ d x y := dist_nonneg
  have sym (x y : ↥s) : d x y = d y x := dist_comm _ _
  have opt := prim_minimum nn sym
  constructor
  · have h : TreeCost dist (univ.image (Subtype.val : ↥s → Plane)) (terminalPrice s) :=
      tree_image opt.1 _ (Subtype.val_injective.injOn) (fun _ _ _ _ => rfl)
    have img : univ.image (Subtype.val : ↥s → Plane) = s := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        exact y.property
      exact fun hx => mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    rw [img] at h
    exact h
  intro w h
  change TreeCost dist s w at h
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simpa [terminalPrice,price] using h.lower (fun _ _ => dist_nonneg) dist_comm
  obtain ⟨z,hz⟩ := ne
  let f : Plane → ↥s := fun x => if hx : x ∈ s then ⟨x,hx⟩ else ⟨z,hz⟩
  have val (x : Plane) (hx : x ∈ s) : (f x).val = x := by simp [f,hx]
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy e
    exact (val x hx).symm.trans ((congrArg Subtype.val e).trans (val y hy))
  have iso (x : Plane) (hx : x ∈ s) (y : Plane) (hy : y ∈ s) : d (f x) (f y) = dist x y := by
    change dist (f x).val (f y).val = _
    rw [val _ hx,val _ hy]
  have img : s.image f = univ := eq_univ_of_forall
    (fun x => mem_image.mpr ⟨x.val,x.property,Subtype.ext (val _ x.property)⟩)
  have t := tree_image h f inj iso
  rw [img] at t
  exact opt.2 t

end Oct.Motion.PlaneLift
