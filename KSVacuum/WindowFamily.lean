import KSVacuum.QuadraticPartition

/-!
# A local criterion for the whole cube of Hessians
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}

structure Comparison (G : Grid I) (α c M V : ℝ) (k : ℕ) (R L : ℝ)
    (Q : (I → ℝ) → Mat I) (J : Type) [Fintype J] where
  radius : 0 ≤ R
  volume : 0 ≤ V
  constant : 0 ≤ L
  geometry : G.Growth V k
  symmetry : ∀ x ∈ closedBall 0 R, (Q x).IsHermitian
  lipschitz : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R,
    Schur (Q x - Q y) (L * ‖x-y‖)
  localize : ∀ x ∈ closedBall 0 R, G.Bound α M (Q x)
  exponent : 0 < α
  gap : 0 < c
  size : 0 ≤ M
  window : ℝ
  doubling : ℝ
  nonneg : 0 ≤ doubling
  count : G.Doubling window doubling
  scale : Hessian.radius doubling α M c ≤ window
  error : ℝ
  small : error + L*R ≤ c/4
  frames : Frames G window c error (Q 0) J

theorem Comparison.family (v : Comparison G α c M V k R L Q J) :
    Family G α (c/2) M V k R L Q := by
  refine ⟨v.radius,v.volume,v.constant,v.geometry,fun x hx => ?_,v.symmetry,v.lipschitz⟩
  have a := mem_closedBall_self (x:=(0 : I → ℝ)) v.radius
  have w := v.lipschitz _ hx _ a
  have z : L * ‖x-0‖ ≤ L*R :=
    mul_le_mul_of_nonneg_left (by rwa [mem_closedBall,dist_eq_norm_sub] at hx) v.constant
  exact v.frames.uniform v.gap v.exponent v.count v.nonneg v.scale
    (v.localize _ a) w ((add_le_add le_rfl z).trans v.small) v.size (v.localize _ hx)

theorem enough_torus (α c M : ℝ) (n m l k : ℕ) [NeZero n] [NeZero m] [NeZero l]
    (p : I → Grid.Sites n m l) (b : I → Fin k)
    (e : Function.Injective (fun i => (p i,b i))) (u : Function.Surjective p) :
    let T := (Grid.torus n m l).pull p
    let r := ⌈radius (k*64) α M c⌉₊
    T.Growth (k*8) 3 ∧ T.Doubling (2*(r:ℝ)) (k*64) ∧ radius (k*64) α M c ≤ 2*(r:ℝ) := by
  intro T r
  obtain ⟨d,g⟩ := Grid.spacetime p b e u r
  exact ⟨g,d,(Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) r])⟩

end KSVacuum.Hessian
