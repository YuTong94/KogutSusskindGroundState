import KSVacuum.MicroEulerLinks

/-!
# Joint complex regularity of the plaquette force and displacement map
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ∞ω}
  {ν : P → Weight N M} {u w : P → Lines N M} {A B : P → Field N M} {p v : P → Path N M}

omit [NeZero N] [NeZero M] in
theorem staple_smooth (a : ∀ x, ContDiff ℂ n (fun y => ν y x))
    (h : ∀ e, ContDiff ℂ n (fun y => u y e)) (e : SpatialEdge N M) :
    ContDiff ℂ n (fun y => staple (ν y) (u y) e) := by
  unfold staple forward backward
  dsimp only
  exact ((a _).smul (((h _).mul (h _)).mul (flipL.contDiff.comp (h _)))).add
    ((a _).smul (((flipL.contDiff.comp (h _)).mul (h _)).mul (h _)))

omit [NeZero N] [NeZero M] in
theorem acceleration_smooth (a : ∀ x, ContDiff ℂ n (fun y => ν y x))
    (h : ∀ e, ContDiff ℂ n (fun y => u y e))
    (b : ∀ e, ContDiff ℂ n (fun y => w y e)) (e : SpatialEdge N M) :
    ContDiff ℂ n (fun y => acceleration (ν y) (u y) (w y) e) := by
  have k := staple_smooth a h e
  exact (((dot_smooth k (h e)).mul (h e)).sub k).sub
    ((dot_smooth (b e) (b e)).mul (h e))

theorem force_smooth (a : ContDiff ℂ n ν) (h : ContDiff ℂ n p) (b : ContDiff ℂ n v) :
    ContDiff ℂ n (fun y => force (ν y) (p y) (v y)) := by
  apply path_smooth_iff.mpr
  exact acceleration_smooth (ν := ν) (u := fun y => split (p y)) (w := fun y => split (v y))
    (contDiff_pi.mp a) (path_smooth_iff.mp h) (path_smooth_iff.mp b)

theorem position_smooth (a : ContDiff ℂ n A) (b : ContDiff ℂ n v) :
    ContDiff ℂ n (fun y => position (A y) (v y)) :=
  ((constantL ℂ).contDiff.comp a).add ((integralL ℂ).contDiff.comp b)

theorem update_smooth (a : ContDiff ℂ n A) (b : ContDiff ℂ n B) (c : ContDiff ℂ n ν)
    (d : ContDiff ℂ n v) :
    ContDiff ℂ n (fun y => update (A y) (B y) (force (ν y)) (v y)) :=
  ((constantL ℂ).contDiff.comp (b.sub a)).add
    ((correctionL ℂ).contDiff.comp (force_smooth c (position_smooth a d) d))

end KSVacuum.Physical.MicroEuler
