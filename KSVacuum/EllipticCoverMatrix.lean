import KSVacuum.EllipticCoverRepresentatives

/-!
# Convergence of spatial sampling matrix entries for a fixed microscopic impulse
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}

def delta (p : Point) : PlaneC := fun x y => if (x,y) = p then 1 else 0

def entry (g f : AxisMap k) (i : Fin 3) (p z : Point) := spatial g f i (delta p) z.1 z.2

def cellEntry (g f : AxisMap k) (m N : ℕ) (i : Fin 3) (p : Point) (z : Site m) : ℂ :=
  kernel2 g f (decide (i=0)) (decide (i=1)) z (reduce N p)

def periodicDelta (N : ℕ) (p : Point) : PlaneC :=
  fun x y => if reduce N (x,y) = reduce N p then 1 else 0

theorem matrix_identity [NeZero N] [NeZero m] {g f : AxisMap k} (u : g.Repeats m N)
    (v : f.Repeats m N) (i : Fin 3) (p z : Point) :
    cellEntry g f m N i p (reduce m z) = spatial g f i (periodicDelta N p) z.1 z.2 := by
  have h := periodic_spatial u v i (pulse (i,reduce N p)) z.1 z.2
  simp only [kernel_pulse,ite_true] at h
  refine h.trans ?_
  congr 1
  funext x y
  simp [periodicDelta,reduce,pulse,EuclideanSpace.single,PiLp.single_apply]

theorem mod_equal [NeZero N] (w : 2*(x-y).natAbs ≤ N) :
    (x:ZMod N) = y ↔ x = y := by
  rw [← sub_eq_zero,← Int.cast_sub,mod_zero w,sub_eq_zero]

theorem delta_limit [NeZero b] (n : ℕ) (hb : 0 < b) (p : Point) :
    PlaneLimit (fun d => periodicDelta (fineCount n b d) p) (delta p) := by
  intro x y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [wide_fine n hb (x-p.1),wide_fine n hb (y-p.2)] with d h₁ h₂
  simp only [delta,periodicDelta,reduce,Prod.mk.injEq,mod_equal h₁,mod_equal h₂,
    show (x,y) = p ↔ x = p.1 ∧ y = p.2 from Prod.ext_iff]

variable (s r : Pattern n) (hb : 0 < b)

def paddedEntry (i : Fin 3) (p : Point) (d : ℕ) :=
  cellEntry ((stage s b d).axis hb) ((stage r b d).axis hb) (width d) (fineCount n b d) i p

variable [NeZero b]

theorem matrix_limit (i : Fin 3) (p z : Point) :
    Tendsto (fun d => paddedEntry s r hb i p d (reduce (width d) z)) atTop
      (𝓝 (entry (s.axis hb) (r.axis hb) i p z)) := by
  simp only [paddedEntry,matrix_identity (regular s hb _).toRepeats (regular r hb _).toRepeats]
  exact (complex_limit s r hb tendsto_id _ _ _ _ (delta_limit n hb p)).const_mul _

theorem padded_bound (i : Fin 3) (p : Point) (d : ℕ) (z : Site (width d)) :
    ‖paddedEntry s r hb i p d z‖ ≤ 1 := by
  rw [paddedEntry,cellEntry,Complex.norm_real,norm_of_nonneg (kernel2_nonneg ..)]
  refine le_trans (le_mul_of_one_le_left (kernel2_nonneg ..) ?_)
    ((mass s hb d).entry (mass r hb d) _ _ _ _)
  exact_mod_cast (s.axis hb).large

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
