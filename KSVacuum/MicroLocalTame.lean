import KSVacuum.MicroLocalAgree

/-!
# Analytic functions with an exponential bound on changes outside a neighborhood
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

structure Tame (r k q : ℝ) (a : SpatialSite N M) (C : ℝ) (f : Source N M) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ ⦃x⦄, Box r k x → ContDiffAt ℂ ∞ f x
  size : ∀ ⦃x⦄, Box r k x → ‖f x‖ ≤ C
  osc : ∀ ⦃x y n⦄, Box r k x → Box r k y → Agree a n x y → ‖f x - f y‖ ≤ C*q^n

theorem Tame.enlarge (b : Tame r k q a C f) (t : C ≤ D) (h : 0 ≤ q) :
    Tame r k q a D f :=
  ⟨b.nonneg.trans t,b.smooth,fun _ hx => (b.size hx).trans t,
    fun _ _ n hx hy u => (b.osc hx hy u).trans (mul_le_mul_of_nonneg_right t (pow_nonneg h n))⟩

theorem Tame.restrict (b : Tame r l q a C f) (s : Small r) (u : k ≤ l) :
    Tame r k q a C f :=
  ⟨b.nonneg,fun _ h => b.smooth (h.mono s u),fun _ h => b.size (h.mono s u),
    fun _ _ _ hx hy t => b.osc (hx.mono s u) (hy.mono s u) t⟩

theorem Tame.add (b : Tame r k q a C f) (d : Tame r k q a D g) :
    Tame r k q a (C+D) (fun x => f x + g x) := by
  refine ⟨add_nonneg b.nonneg d.nonneg,fun _ h => (b.smooth h).add (d.smooth h),
    fun _ h => (norm_add_le ..).trans (add_le_add (b.size h) (d.size h)),?_⟩
  intro x y n hx hy u
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (b.osc hx hy u) (d.osc hx hy u))

theorem Tame.mul (b : Tame r k q a C f) (d : Tame r k q a D g) :
    Tame r k q a (2*C*D) (fun x => f x * g x) := by
  have h := b.nonneg
  have t := d.nonneg
  refine ⟨by positivity,fun _ z => (b.smooth z).mul (d.smooth z),?_,?_⟩
  · intro x hx
    rw [norm_mul]
    exact (mul_le_mul (b.size hx) (d.size hx) (norm_nonneg _) h).trans
      (by linarith only [mul_nonneg h t])
  intro x y n hx hy u
  rw [show f x*g x - f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul (b.osc hx hy u) (d.size hx) (norm_nonneg _)
      ((norm_nonneg _).trans (b.osc hx hy u)))
    (mul_le_mul (b.size hy) (d.osc hx hy u) (norm_nonneg _) h)).trans_eq (by ring)

end KSVacuum.Physical.MicroEuler.Locality
