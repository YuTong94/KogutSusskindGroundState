import KSVacuum.EllipticStencil

/-!
# Commuting readback down to a single microscopic face
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {g f : AxisMap r}

structure Readback (r N m : ℕ) [NeZero N] [NeZero m] where
  root : Site m → Site N
  get : Bool → Bool → Nodes N →ₗ[ℂ] Nodes m
  support : ∀ a b j, Supported (get a b) r (root j) j
  east : ∀ b v, get true b (difference r 0 N v) = difference 1 0 m (get false b v)
  north : ∀ a v, get a true (difference r 1 N v) = difference 1 1 m (get a false v)

omit [NeZero N] in
theorem stencil_east (h : g.Repeats m N) (f : AxisMap r) (b : Bool) (v : Nodes N) :
    stencil g f N m true b (difference r 0 N v) =
      difference 1 0 m (stencil g f N m false b v) := by
  apply (node m).injective
  rw [stencil_apply,difference_node,difference_node,stencil_apply,gradient_smul]
  exact congrArg ((r:ℂ) • ·) (tensor_east h f b (node N v))

omit [NeZero N] in
theorem stencil_north (g : AxisMap r) (h : f.Repeats m N) (a : Bool) (v : Nodes N) :
    stencil g f N m a true (difference r 1 N v) =
      difference 1 1 m (stencil g f N m a false v) := by
  apply (node m).injective
  rw [stencil_apply,difference_node,difference_node,stencil_apply,gradient_smul]
  exact congrArg ((r:ℂ) • ·) (tensor_north g h a (node N v))

namespace Readback

def micro (N : ℕ) [NeZero N] : Readback 1 N N where
  root := id
  get _ _ := LinearMap.id
  support _ _ z v := by
    rw [Nat.cast_one,one_mul,LinearMap.id_apply]
    exact single_le_sum (f := fun x => ‖v x‖) (fun _ _ => norm_nonneg _) (by
      simp [Hessian.Grid.d,Hessian.Grid.self])
  east _ _ := rfl
  north _ _ := rfl

def patterns {b n : ℕ} (s u : Pattern n) (hb : 0 < b)
    (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N)
    (hu : ∀ i : ℤ, u.p (i+b*m) = u.p i + N) : Readback (b*n) N m where
  root := anchor (s.axis hb) (u.axis hb) N
  get := stencil (s.axis hb) (u.axis hb) N m
  support := stencil_supported (pattern_mass s hb hs) (pattern_mass u hb hu)
  east := stencil_east (s.repeats hb hs) _
  north := stencil_north _ (u.repeats hb hu)

def actual {b : ℕ} (s : Grid N (b*m)) (hb : 0 < b) (hn : 100 ≤ s.pitch) :
    Readback (b*s.pitch) N m :=
  let h : ∀ i : ℤ, (Pattern.actual s hn).p (i+b*m) = (Pattern.actual s hn).p i + N :=
    fun i => by simpa only [Pattern.actual,Nat.cast_mul] using s.knot_period i
  patterns _ _ hb h h

variable (D : Readback r N m)

def edge (a : Fin 3) := D.get (decide (a = 0)) (decide (a = 1))

theorem edge_gradient {a : Fin 3} (w : a ≠ 2) (v : Nodes N) :
    D.edge a (difference r a N v) = difference 1 a m (D.get false false v) := by
  fin_cases a
  · exact D.east false _
  · exact D.north false _
  contradiction

theorem spatial_curl (u : Fields N) :
    D.get true true (magneticCurl r N u) =
      difference 1 0 m (D.edge 1 (component 1 N u)) -
      difference 1 1 m (D.edge 0 (component 0 N u)) := by
  rw [magneticCurl,LinearMap.sub_apply,comp_apply,comp_apply,map_sub,D.east,D.north]
  rfl

end Readback

end KSVacuum.Uneven.Slab.Elliptic
