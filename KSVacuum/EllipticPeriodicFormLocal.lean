import KSVacuum.EllipticPeriodicFormNeighborhood

/-!
# An absolute local bound which counts every site only once, even across seams
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

open Hessian
variable (w : g.Regular m N) (p : f.Regular l M) (b₁ : ColumnMass g m N)
    (b₂ : ColumnMass f l M) {v : Nodes L}

def stencilSites (g f : AxisMap k) (N M L : ℕ) [NeZero N] [NeZero M] (j : Plane m l) :=
  (windowSites g f N M j).image (pick g f m l L)

include w p b₁ b₂ in
theorem probe_support (a b : Bool) (x y : ℤ) (e : Invariant h q v) :
    (k:ℝ) * ‖probe g f L a b x y v‖ ≤
      ∑ z ∈ stencilSites g f N M L ((x:ZMod m),(y:ZMod l)), ‖v z‖ := by
  rw [probe_formula w.toRepeats p.toRepeats a b x y e,stencilSites,sum_image (pick_inj h q g f m l).injOn]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum,windowSites,sum_filter]
  refine sum_le_sum fun u _ => ?_
  by_cases b₃ : kernel g f a b ((x:ZMod m),(y:ZMod l)) u = 0
  · simp only [b₃,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
    split <;> simp
  rw [ite_eq_left (kernel_support b₃),norm_mul,Complex.norm_real,
    norm_of_nonneg (kernel_nonneg ..),← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (kernel_bound w.toRepeats p.toRepeats b₁ b₂ _ _ _ _)

include w p b₁ b₂ in
theorem local_probe (a b : Bool) (x y : ℤ) (e : Invariant h q v)
    {z : Plane m l} (r : (grid m l).d ((x:ZMod m),(y:ZMod l)) z ≤ 1) :
    ‖probe g f L a b x y v‖ ≤ 16 * ‖cut (zone g f N M L (neighbors z)) v‖ := by
  let j : Plane m l := (x,y)
  let S := stencilSites g f N M L j
  have t : S ⊆ zone g f N M L (neighbors z) := image_mono (pick g f m l L) (sites_subset w p r)
  have d : √(S.card:ℝ) ≤ 16*k :=
    sqrt_le_iff.mpr ⟨by positivity,(Nat.cast_le.mpr card_image_le).trans (window_size g f j)⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast g.large)
  refine ((probe_support w p b₁ b₂ a b x y e).trans (l1_window S v)).trans ?_
  rw [← mul_assoc,mul_comm (k:ℝ)]
  exact mul_le_mul d (cut_mono t v) (norm_nonneg _) (by positivity)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
