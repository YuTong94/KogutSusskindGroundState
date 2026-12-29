import KSVacuum.EllipticCoverEnergyFlowPeriod

/-!
# Moving the actual half-open integration patch
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {g f : AxisMap k} {M l T : ℕ} {j : Index} {c B α : ℝ}
    {X Y : Fields₂} {v : Energy.Lattice}
variable (h : g.Repeats m N) (q : f.Repeats l M) (T : ℕ) (d : Energy.Lattice)
    (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)

include h in
theorem shifted_knot (i d : ℤ) : g.t (i+d*m) = g.t i + d*N := by
  have w : Function.Periodic (fun z : ℤ => g.t (i+z*m) - z*N) 1 := by
    intro z
    simp only [add_mul,one_mul,← add_assoc,h.knot]
    abel
  have b := w.int_mul d 0
  simp only [Int.cast_id,mul_one,zero_add,zero_mul,add_zero,sub_zero] at b
  exact sub_eq_iff_eq_add.mp b

include h q in
theorem shifted_offsets (v : Energy.Lattice) :
    offsets g f (v + stride T m l d) = offsets g f v := by
  simp only [offsets,stride,Prod.fst_add,Prod.snd_add,add_right_comm v.2.1 (d.2.1*m) 1,
    add_right_comm v.2.2 (d.2.2*l) 1,shifted_knot h,shifted_knot q,add_sub_add_right_eq_sub]

include h q in
theorem shifted_corner (v : Energy.Lattice) (x : Point) :
    atOffset (corner g f (v + stride T m l d)) x =
      atOffset (corner g f v) x + stride T N M d := by
  simp only [atOffset,corner,stride,Prod.fst_add,Prod.snd_add,shifted_knot h,shifted_knot q,
    ← add_assoc,Prod.mk_add_mk]

theorem sample_inner (g f : AxisMap k) (v : Energy.Lattice) (c t : ℝ)
    (X Y : Fields₂) (a : Fin 3) :
    ⟪samples g f v c t X a,samples g f v c t Y a⟫_ℂ =
      ∑ i ∈ offsets g f v,
        ⟪inside axes k c t X a (atOffset (corner g f v) i),
          inside axes k c t Y a (atOffset (corner g f v) i)⟫_ℂ := by
  rw [PiLp.inner_apply,← sum_attach (offsets g f v)]
  rfl

include h q z hc in
theorem Responses.shift_inner (v : Energy.Lattice) (i j : Index) (t : ℝ) (a : Fin 3) :
    ⟪D.curve (v + stride T m l d) (Energy.offset (stride T m l d) i) t a,
      D.curve (v + stride T m l d) (Energy.offset (stride T m l d) j) t a⟫_ℂ =
      ⟪D.curve v i t a,D.curve v j t a⟫_ℂ := by
  simp only [Responses.curve,sample_inner,shifted_offsets h q,shifted_corner h q,
    D.shift_inside h q T d z hc]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
