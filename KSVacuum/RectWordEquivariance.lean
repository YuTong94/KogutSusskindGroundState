import KSVacuum.RectWordBlock

/-!
# Gauge equivariance and reversal, including at zero mean
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open scoped Quaternion
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (U : Edge N M T → GroupQ)
  (v : Vert n m l) (s : P.Star) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l]
variable (H : Vert N M T → GroupQ)

namespace Mesh

theorem raw_back :
    P.raw U (other v p) (flipPort p) = star (P.raw U v p) := by
  simp only [raw,avg,word_back,inv_repr,Quaternion.star_smul,star_sum]

theorem out_back : P.blockOut U (other v p) (flipPort p) = (P.blockOut U v p)⁻¹ := by
  rw [blockOut,raw_back,word_back,normalize_inverse,blockOut]

theorem outgoing_block : outgoingValue (P.block U) v p = P.blockOut U v p := by
  rcases p with ⟨i,b⟩
  cases b
  · rfl
  have e := P.out_back U v (i,true)
  rw [← inv_inj,inv_inv] at e
  exact e

theorem raw_gauge : P.raw (changeFrame U H) v p =
    reprQ (H (P.anchor v))⁻¹ * P.raw U v p * reprQ (H (P.anchor (other v p))) := by
  simp only [raw,word_gauge,map_mul,avg_mul_right,avg_mul_left]

theorem out_gauge : P.blockOut (changeFrame U H) v p = (H (P.anchor v))⁻¹ *
    P.blockOut U v p * H (P.anchor (other v p)) := by
  rw [blockOut,raw_gauge,word_gauge,normalize_two,blockOut]

theorem block_gauge :
    P.block (changeFrame U H) = changeFrame (P.block U) (H ∘ P.anchor) := by
  funext e
  exact P.out_gauge U e.1 (e.2,false) H

end Mesh

end KSVacuum.Haar.Forest.Rect
