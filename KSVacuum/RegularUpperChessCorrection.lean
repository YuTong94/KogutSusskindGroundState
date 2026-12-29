import KSVacuum.RegularUpperChessFamilies
import KSVacuum.RegularUpperChessVolume
import KSVacuum.RegularUpperTailMarks

/-!
# Assembling the pressure charges at the successive transverse lengths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

namespace Family

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {N' M' T' m n l : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T'] [NeZero m] [NeZero n] [NeZero l]
  (X : Family I N a) (Y : Family J M b) (S : Family H T c)
  (A : Shorter N N' a m) (B : Shorter M M' b n) (C : Shorter T T' c l)
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)

variable {D : PeriodBand} {E V : ℝ} {f : Tile a b c → ℝ}
  (d₀ : D.Oscillates d s E) (u : D.Fits N M T) (v : D.Fits N' M' T')
  (j : physicalVolume N M T d s ≤ V)
include p q h d₀ u v j

theorem corrected {P : ℝ} (b₀ : BoundedMark f)
    (e : value (copies A.cut) (copies B.cut) (copies C.cut) d s f / Z N' M' T' d s ≤
      P ^ ((2*m)*(2*n)*(2*l)))
    (x : value X Y S d s f ≤
      value (copies A.cut) Y S d s f ^ ((Fintype.card I:ℝ)/((2*m:ℕ):ℝ)) *
        Z N M T d s ^ (1 - (Fintype.card I:ℝ)/((N:ℝ)/(a+1))))
    (y : value (copies A.cut) Y S d s f ≤
      value (copies A.cut) (copies B.cut) S d s f ^ ((Fintype.card J:ℝ)/((2*n:ℕ):ℝ)) *
        Z N' M T d s ^ (1 - (Fintype.card J:ℝ)/((M:ℝ)/(b+1))))
    (t : value (copies A.cut) (copies B.cut) S d s f ≤
      value (copies A.cut) (copies B.cut) (copies C.cut) d s f ^
        ((Fintype.card H:ℝ)/((2*l:ℕ):ℝ)) *
        Z N' M' T d s ^ (1 - (Fintype.card H:ℝ)/((T:ℝ)/(c+1)))) :
    RepeatedArray.Marked (value X Y S d s f / Z N M T d s) P (V*E)
      (Fintype.card I * Fintype.card J * Fintype.card H) := by
  have r : D.Fits N' M T := ⟨⟨v.1.1,u.1.2⟩,⟨v.2.1,u.2.2⟩⟩
  have w : D.Fits N' M' T :=
    ⟨⟨v.1.1,v.1.2.1,u.1.2.2⟩,⟨v.2.1,v.2.2.1,u.2.2.2⟩⟩
  have j₁ := (volume_le p q A.le (le_refl M) (le_refl T)).trans j
  have j₂ := (volume_le p q A.le B.le (le_refl T)).trans j
  have j₃ := (volume_le p q A.le B.le C.le).trans j
  have a₁ := d₀.axis_step p q u r j₁ h (A.volumeX d s)
    (nonneg _ _ _ p q h b₀) (NeZero.pos (2*m)) X.fits A.lower x
  have a₂ := d₀.axis_step p q r w j₂ h (B.volumeY d s)
    (nonneg _ _ _ p q h b₀) (NeZero.pos (2*n)) Y.fits B.lower y
  have a₃ := d₀.axis_step p q w v j₃ h (C.volumeT d s)
    (nonneg _ _ _ p q h b₀) (NeZero.pos (2*l)) S.fits C.lower t
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,le_rfl,a₁,a₂,a₃,e⟩

end Family
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
