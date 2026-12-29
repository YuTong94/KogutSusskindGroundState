import KSVacuum.CoverKernelSpanSingle

/-!
# Composing the common readback through a further temporal slab
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open scoped Quaternion
open Atlas TreeChart Multiplicative Mesh
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy Exhaustion.Energy.Flow

variable {k n m l N M T : ℕ}
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] [NeZero k]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}
variable {child : PeriodicGrid.Family u v N M X Y c B β}
  {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {Q : Mesh k N M (l*k) n m l}
  {D : Responses u v c}
  {F : (Edge n m l → Color) → Edge N M (l*k) → ℍ}
  {room : Context X Y L c B β}

open Blocking

/-- Advance both faces by the same subinterval of the new slab. The old
observation remains at its original microscopic site and resolution. -/
theorem Signal.push (h : Step child parent Q D F)
    {J : Readback d L o} {z : Elliptic.Site o} {x : Vert N M (l*k)}
    {R : Edge n m l → Color} {a : Fin 3} {mag : ℂ} {elec : Fin 3 → ℂ}
    (w : Signal room child p J z x (colourField (F R)) a mag elec) :
    Signal room parent (p*k) J z (Q.parentCell x) R a mag elec := by
  obtain ⟨t₀,τ,ht,lo,hi,old⟩ := w.reads
  simp only [imaginary_colourField _ (h.least R).1] at old
  obtain ⟨t,j,hj,e⟩ := time_index (k := k) (l := l) x.2.2.val
  have idx : t₀ = address k t j := by
    apply (ZMod.finEquiv (l*k)).injective
    rw [←ht,←e,Int.cast_natCast,map_natCast,ZMod.natCast_zmod_val]
  have inv : ((p*k:ℕ):ℝ)⁻¹ = (k:ℝ)⁻¹*(p:ℝ)⁻¹ := by rw [Nat.cast_mul,mul_inv,mul_comm]
  have y := (h.channel room R a).readings h.east h.north room.hX room.hY _
    room.hc (columns parent room.hc l) (columns child room.hc (l*k)) _
    parent.east.toRepeats parent.north.toRepeats child.east.toRepeats child.north.toRepeats
    J w.level t j hj
  obtain ⟨low,high⟩ := time_bounds hj
  refine ⟨?_,?_,t,moment k j τ,time_owner Q h.time t x j hj e,?_,?_,?_⟩
  · rw [inCell,h.east.nested.index Q.east.periodic,h.north.nested.index Q.north.periodic]
    exact congrArg (inCell Q.east.axis Q.north.axis n m) w.center
  · rw [inv]
    exact refine_level (Level.of_ratio u'.large Q.east.axis.large h.east.units) w.level
  · exact add_nonneg low (mul_nonneg (by positivity) lo)
  · rw [moment,inv,add_assoc,←mul_add]
    exact le_trans (add_le_add le_rfl
      (mul_le_of_le_one_right (by positivity) hi)) high
  constructor
  · have eq := congrArg (fun f : Nodes o => f z) (y.1 τ ⟨lo,by linarith only [hi,w.level.radius]⟩)
    rw [Blocking.space,← idx] at eq
    exact old.1.trans eq
  intro i hi'
  have eq := congrArg (fun f : Nodes o => f z) (y.2 i hi' τ lo hi)
  rw [Blocking.temporal,← idx] at eq
  rw [inv]
  exact (old.2 i hi').trans eq

end KSVacuum.Haar.Forest.Rect.Linearized.Span
