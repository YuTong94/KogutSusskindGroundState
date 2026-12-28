import KSVacuum.EllipticTraceSmoothing

/-!
# Translation commutes with radial kernels and moves the center of a square
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
open Hessian

omit [NeZero N] in
theorem dist_translate (z x y : Site N) :
    (PlaneGrid N).d (z+y) (x+y) = (PlaneGrid N).d z x := by
  simp [Grid.d,PlaneGrid,Grid.box,Grid.cycle,add_sub_add_right_eq_sub]

omit [NeZero N] in
theorem profile_step (k : ℕ) (α : ℝ) (z x : Site N) :
    profile k α z (z+x) = profile k α 0 x := by
  unfold profile
  rw [← dist_translate 0 x z,zero_add,add_comm x z]

theorem box_translate (k : ℕ) (R : ℝ) (z x y : Site N) :
    x+y ∈ box k R (z+y) ↔ x ∈ box k R z := by
  rw [mem_box,mem_box,dist_translate]

def shiftBy (y : Site N) (v : Nodes N) : Nodes N :=
  WithLp.toLp 2 fun x => v (x+y)

omit [NeZero N] in
theorem shiftBy_at (y : Site N) (v : Nodes N) (x : Site N) :
    shiftBy y v x = v (x+y) := rfl

theorem shiftBy_norm (y : Site N) (v : Nodes N) : ‖shiftBy y v‖ = ‖v‖ := by
  rw [← sqrt_sq (norm_nonneg (shiftBy y v)),← sqrt_sq (norm_nonneg v),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight y) (fun x => ‖v x‖^2))

theorem cut_shift (k : ℕ) (R : ℝ) (v : Nodes N) (z y : Site N) :
    ‖cut (box k R z) (shiftBy y v)‖ = ‖cut (box k R (z+y)) v‖ := by
  rw [← shiftBy_norm y (cut (box k R (z+y)) v)]
  congr 1
  ext x
  simp only [cut_at,shiftBy_at,box_translate]

theorem convolution (k : ℕ) (F : ℝ → ℝ) (v : Nodes N) :
    radial k N F v = ∑ y, entry (radial k N F) 0 y • shiftBy y v := by
  ext x
  rw [action,coe_sum,← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun y _ => ?_
  change entry _ x (y+x) * v (y+x) = _
  rw [PiLp.smul_apply,smul_eq_mul,shiftBy_at,add_comm x y,← radial_shift k F 0 y x,zero_add]

def restrict (S : Finset (Site N)) : Nodes N →ₗ[ℂ] Nodes N where
  toFun := cut S
  map_add' := cut_add S
  map_smul' a v := by
    ext x
    by_cases h : x ∈ S <;> simp [cut_at,h]

theorem window_action (k : ℕ) (F : ℝ → ℝ) (v : Nodes N) (R : ℝ) (z : Site N) :
    ‖cut (box k R z) (radial k N F v)‖ ≤
    ∑ y, ‖entry (radial k N F) 0 y‖ * ‖cut (box k R (z+y)) v‖ := by
  change ‖restrict (box k R z) _‖ ≤ _
  rw [convolution,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [map_smul,norm_smul]
  exact le_of_eq (congrArg (_ * ·) (cut_shift k R v z y))

end KSVacuum.Uneven.Slab.Elliptic
