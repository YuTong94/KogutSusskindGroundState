import KSVacuum.RegularUpperPressureBand
import KSVacuum.RegularUpperTailArray

/-!
# The cost of normalizing a single reflected strip
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
namespace MicroSlice
variable {a c : ℝ} {N M T N' M' T' : ℕ}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']

open RepeatedArray

def physicalVolume (N M T : ℕ) (a c : ℝ) := (N*a)*(M*a)*(T*(c*a))

theorem physicalVolume_pos (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T]
    (p : 0 < a) (q : 0 < c) : 0 < physicalVolume N M T a c := by
  have u : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have v : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have w : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
  unfold physicalVolume
  positivity

theorem pressure_times (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T]
    (p : 0 < a) (q : 0 < c) :
    physicalVolume N M T a c * pressure N M T a c = log (Z N M T a c) :=
  mul_div_cancel₀ _ (physicalVolume_pos N M T p q).ne'

variable {D : PeriodBand} {E L R V : ℝ}
  (h : D.Oscillates a c E) (p : 0 < a) (q : 0 < c)
  (u : D.Fits N M T) (v : D.Fits N' M' T')
  (w : physicalVolume N' M' T' a c = (R/L) * physicalVolume N M T a c)
  (j : physicalVolume N' M' T' a c ≤ V)
include p q w in
theorem pressure_correction :
    RepeatedArray.correction (Z N M T a c) (Z N' M' T' a c) L R =
      physicalVolume N' M' T' a c * (pressure N' M' T' a c - pressure N M T a c) := by
  rw [RepeatedArray.correction,mul_sub,pressure_times _ _ _ p q,w,mul_assoc,pressure_times _ _ _ p q]

include h p q u v w j in
theorem PeriodBand.Oscillates.correction_bound :
    |RepeatedArray.correction (Z N M T a c) (Z N' M' T' a c) L R| ≤ V * E := by
  rw [pressure_correction p q w,abs_mul,abs_of_pos (physicalVolume_pos _ _ _ p q)]
  exact mul_le_mul j (h v u) (abs_nonneg _) ((physicalVolume_pos _ _ _ p q).le.trans j)

include h p q u v j in
theorem PeriodBand.Oscillates.axis_step {x m : ℕ} {A B : ℝ} (s : 36*(a*c) ≤ 1)
    (r : physicalVolume N' M' T' a c = (x/L) * physicalVolume N M T a c)
    (b : 0 ≤ B) (t : 0 < x) (f : m ≤ L) (l : L/2 ≤ x)
    (strip : A ≤ B ^ ((m:ℝ)/x) * Z N M T a c ^ (1-(m:ℝ)/L)) :
    AxisStep A (Z N M T a c) B (Z N' M' T' a c) L m x (V*E) :=
  ⟨Z_positive _ _ _ p q s,Z_positive _ _ _ p q s,b,t,f,l,
    (le_abs_self _).trans (h.correction_bound p q u v r j),strip⟩

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
