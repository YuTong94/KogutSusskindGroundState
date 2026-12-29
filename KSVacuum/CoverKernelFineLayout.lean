import KSVacuum.CoverKernelFineReadout
import KSVacuum.FineGrid

/-!
# Microscopic samples as a rectangular Haar field, including each retained plane
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical
variable {N T l k : ℕ} [NeZero N] [NeZero T]

def flatten (N : ℕ) [NeZero N] (e : T = l*(k+1)) :
    Projection.Fine N l k ≃ᵐ (Rect.Edge N N T → GroupQ) := by
  subst T
  exact (pack (Config N) (Gauge N) l k).symm.trans
    ((ringBonds N (l*(k+1))).trans (latticeBonds N (l*(k+1))))

abbrev baseLaw (N l k : ℕ) : Measure (Projection.Fine N l k) :=
  (base (law N) l).prod (base (microLaw (law N) (temporal N) k) l)

theorem flatten_law (e : T = l*(k+1)) :
    MeasurePreserving (flatten N e) (baseLaw N l k) (product probability (Rect.Edge N N T)) := by
  subst T
  have a := (pack_law (law N) (temporal N) l k).symm (pack (Config N) (Gauge N) l k)
  exact latticeBonds_law.comp ((ringBonds_law N (l*(k+1))).comp a)

theorem flatten_read (hn : 0 < N) (e : T = l*(k+1)) (z : Projection.Fine N l k) (i : Fin l) :
    read (flatten N e z) (i.val*(↑(k+1):ℤ)) = field hn (z.1 i) := by
  subst T
  let t : Fin (l*(k+1)) := finProdFinEquiv (i,0)
  have f : (i.val:ℤ)*(↑(k+1):ℤ) = (t.val:ℤ) := by
    dsimp only [t]
    rw [finProdFinEquiv_apply_val,Fin.val_zero,zero_add,mul_comm,Nat.cast_mul]
  rw [f]
  exact (read_ring hn ((pack (Config N) (Gauge N) l k).symm z) t).trans
    (congrArg (field hn) (unpack_plane z i))

variable {m n j : ℕ} {hm : 1 < m} {x : ℝ} (g : Weak.Split m hm N x)
  (f : (Plan.manuscript m hm N).2.factor g.L = n*m^j)

omit [NeZero N] [NeZero T] in
include f in
theorem subdivision (l : ℕ) : l*n*m^j = l*(Microscopic.inside g+1) := by
  rw [Microscopic.inside,Nat.sub_add_cancel ((Plan.manuscript m hm N).2.factor_pos _),f,mul_assoc]

omit [NeZero T] in
theorem retained_read [NeZero (l*n*m^j)] (hn : 0 < N)
    (z : Microscopic.SampleSpace g l) (i : Fin l) :
    read (flatten N (subdivision g f l) z) (i.val*(↑(n*m^j):ℤ)) = field hn (z.1 i) := by
  have h : Microscopic.inside g+1 = n*m^j :=
    (Nat.sub_add_cancel ((Plan.manuscript m hm N).2.factor_pos g.L)).trans f
  exact (congrArg (read (flatten N (subdivision g f l) z))
    (congrArg (fun r : ℕ => (i.val:ℤ)*(r:ℤ)) h.symm)).trans
      (flatten_read hn (subdivision g f l) z i)

end KSVacuum.Haar.Forest.Rect.Slices
