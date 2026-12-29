import KSVacuum.EllipticRead

/-!
# The four tensor readbacks and their support bounds
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {g f : AxisMap r}

def stencil (g f : AxisMap r) (N m : ℕ) (a b : Bool) : Nodes N →ₗ[ℂ] Nodes m :=
  (r:ℂ) • ((node m).symm.toLinearMap.comp
    ((complexify (average g f a b N m)).comp (node N).toLinearMap))

omit [NeZero m] [NeZero N] in
theorem stencil_apply (g f : AxisMap r) (a b : Bool) (v : Nodes N) :
    node m (stencil g f N m a b v) =
      (r:ℂ) • complexify (average g f a b N m) (node N v) := by
  simp only [stencil,LinearMap.smul_apply,comp_apply,LinearEquiv.coe_toLinearMap,map_smul,
    LinearEquiv.apply_symm_apply]

omit [NeZero m] in
theorem stencil_kernel (g f : AxisMap r) (a b : Bool) (v : Nodes N) (j : Site m) :
    stencil g f N m a b v j = ∑ x, (kernel2 g f a b j x:ℂ) * v x :=
  complex_kernel g f a b j (node N v)

omit [NeZero m] in
theorem stencil_supported_entry
    (d : ∀ a b (x : Site N) (j : Site m), (r:ℝ) * kernel2 g f a b j x ≤ 1)
    (a b : Bool) (j : Site m) :
    Supported (stencil g f N m a b) r (anchor g f N j) j := by
  intro v
  rw [stencil_kernel]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro x _
  by_cases h : kernel2 g f a b j x = 0
  · simp only [h,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    split <;> simp
  have p := kernel2_support h
  rw [Hessian.Grid.flip] at p
  rw [ite_eq_left p,norm_mul,Complex.norm_real,norm_of_nonneg (kernel2_nonneg ..),← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (d _ _ _ _)

theorem stencil_supported (d : ColumnMass g m N) (e : ColumnMass f m N)
    (a b : Bool) (j : Site m) :
    Supported (stencil g f N m a b) r (anchor g f N j) j :=
  stencil_supported_entry (d.entry e) a b j

omit [NeZero m] [NeZero N] in
theorem stencil_node (g f : AxisMap r) :
    stencil g f N m false false = Slab.M g f N m := rfl

omit [NeZero m] [NeZero N] in
theorem stencil_link (g f : AxisMap r) (a : Fin 3) (u : Fields N) :
    component a m (L g f N m u) =
    stencil g f N m (decide (a = 0)) (decide (a = 1)) (component a N u) := by
  apply (node m).injective
  rw [stencil_apply]
  change field m (L g f N m u) a = _
  rw [L_apply]
  rfl

omit [NeZero N] in
theorem difference_node (r : ℕ) (a : Fin 3) (u : Nodes N) :
    node N (difference r a N u) = gradient r 0 (node N u) a := by
  change field N (G r 0 N u) a = _
  rw [G_apply]

def ReadsGradient (g : AxisMap r) (m N : ℕ) :=
  ∀ u, g.read true N m (diff r u) = diff 1 (g.read false N m u)

omit [NeZero m] [NeZero N] in
theorem tensor_east_of_gradient (h : ReadsGradient g m N) (f : AxisMap r) (b : Bool) (v : CPlane N) :
    complexify (average g f true b N m) (cdx r v) =
      cdx 1 (complexify (average g f false b N m) v) := by
  apply Uneven.parts <;> simp only [re_complexify,im_complexify,re_cdx,im_cdx] <;>
    exact column_diff _ h _

omit [NeZero N] in
theorem tensor_east (h : g.Repeats m N) (f : AxisMap r) (b : Bool) (v : CPlane N) :
    complexify (average g f true b N m) (cdx r v) =
      cdx 1 (complexify (average g f false b N m) v) :=
  tensor_east_of_gradient h.read_gradient f b v

omit [NeZero m] [NeZero N] in
theorem tensor_north_of_gradient (g : AxisMap r) (h : ReadsGradient f m N) (a : Bool) (v : CPlane N) :
    complexify (average g f a true N m) (cdy r v) =
      cdy 1 (complexify (average g f a false N m) v) := by
  apply Uneven.parts <;> simp only [re_complexify,im_complexify,re_cdy,im_cdy] <;>
    exact row_diff _ h _

omit [NeZero N] in
theorem tensor_north (g : AxisMap r) (h : f.Repeats m N) (a : Bool) (v : CPlane N) :
    complexify (average g f a true N m) (cdy r v) =
      cdy 1 (complexify (average g f a false N m) v) :=
  tensor_north_of_gradient g h.read_gradient a v

end KSVacuum.Uneven.Slab.Elliptic
