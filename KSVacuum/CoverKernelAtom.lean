import KSVacuum.CoverKernelEnvelope
import KSVacuum.RectHessianCounting

/-!
# Uniform marked row mass for all fine roots and all tensor slots
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]


abbrev Atom (N M T d : ℕ) := Vert N M T × Slots d

def layout (d : ℕ) (t : Atom N M T d) := labels (free P) (TreeChart.root t.1) t.2

def monomials (W : ∀ e, (Vars P e → ℝ) → GroupQ) (A : Coefficient d)
    (t : Atom N M T d) := localTerm W A (TreeChart.root t.1) t.2

variable {W : ∀ e, (Vars P e → ℝ) → GroupQ} {A : Coefficient d}

theorem all_stencils (h : ∀ e, Jets.Link r (W e) D) (b : Jets.LogBound r C)
    (a : 0 < α) (w : Controlled A α R) :
    Stencils r (monomials P W A)
      (fun j t _ => Jets.envelope A (TreeChart.root t.1) r C D α j t.2) := by
  refine ⟨fun t => (local_stencils (TreeChart.root t.1) h b a w).smooth t.2,?_,
    fun j l t => (local_stencils (TreeChart.root t.1) h b a w).bound j l t.2⟩
  intro j _
  have t : Summable (fun t : Atom N M T d =>
      Series.weight α (TreeChart.root t.1) t.2 * |A (TreeChart.root t.1) t.2|) :=
    (summable_prod_of_nonneg (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _))).mpr
      ⟨fun x => (w (TreeChart.root x)).1,(hasSum_fintype _).summable⟩
  simp only [Fintype.sum_unique]
  exact t.mul_left _

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem coeff_mass (w : Controlled A α R) (x : Vert N M T) :
    Mass (fun s => Series.weight α (TreeChart.root x) s * |A (TreeChart.root x) s|) R :=
  ⟨fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _),(w (TreeChart.root x)).1,(w (TreeChart.root x)).2⟩

def bound (k d : ℕ) (C D α R : ℝ) :=
  majorant k α (Jets.price 2 d 2 C D (α/2)) * (R * Mesh.cellCost k (rate k α))

theorem price_mass (h : ∀ e, Jets.Link 2 (W e) D) (b : Jets.LogBound 2 C)
    (a : 0 < α) (w : Controlled A α R) (u : P.Scalar → ℝ) (i : P.Scalar) :
    Mass (fun t =>
      Sheets.price P.location (rate k α) (layout P d t) (monomials P W A t) u i)
      (bound k d C D α R) := by
  have p := rate_pos a (show 0 < k by have := P.east.large; omega)
  have m : Mass (fun x => exp (-rate k α * P.siteDist (P.parentCell x) i))
      (Mesh.cellCost k (rate k α)) :=
    ⟨fun _ => (exp_pos _).le,(hasSum_fintype _).summable,by rw [tsum_fintype]; exact P.root_sum p i⟩
  have l := m.pairs (b:=fun x s => Series.weight α (TreeChart.root x) s * |A (TreeChart.root x) s|)
    (coeff_mass w (0 : Vert N M T)).pos (coeff_mass w)
  have z := Jets.price_nonneg (d:=d) b (half_pos a) (h (0,0)).scale 2
  refine (l.scale (majorant_nonneg (k:=k) a z)).mono (fun t => ?_) (fun t => ?_)
  · unfold Sheets.price
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    unfold charge
    split <;> positivity
  refine (root_price P t.1 t.2 A u i h b a).trans_eq ?_
  ring

end Physical

end KSVacuum.Hessian.Cover
