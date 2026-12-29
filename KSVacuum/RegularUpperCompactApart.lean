import KSVacuum.RegularUpperCompactStop
import KSVacuum.RectLocalNear

/-!
# Separation of opposite temporal bands at any level
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {l : ℕ}

namespace FixedStop
variable {D : ℕ} {i j : ZMod l}

/-- Discrete half-period separation, allowing a collar of four cell lengths. -/
theorem apart (e : 2 ∣ l) (size : 20*D < l)
    (a : Around (l/8) (0 : ZMod l) i)
    (b : Around (l/8) ((l/2:ℕ) : ZMod l) j) : ¬ Around (4*D) i j := by
  intro h
  obtain ⟨v,t,g⟩ := (a.trans h).trans b.symm
  rw [zero_add] at g
  have w : (((l/2:ℕ):ℤ) : ZMod l) = (v : ZMod l) := by simpa only [Int.cast_natCast] using g
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp w
  have f := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs u (by omega)
  omega

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
