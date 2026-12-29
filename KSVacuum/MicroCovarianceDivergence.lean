import KSVacuum.MicroCovarianceAngular

/-!
# Covariance of a linkwise divergence, Laplacian and gradient contraction
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

variable {f g a b : Source N M} (e : SpatialEdge N M)

theorem divergence {F G : Fin 3 → Source N M} (u : ∀ i, RealSource r (F i))
    (v : ∀ i, RealSource r (G i)) (q : ∀ i,
      R.Covariant r (F i) (fun x => mix (R.basis e.1) i fun j => G j x)) :
    R.Covariant r (fun x => ∑ i, angularC (R.edge e) i (F i) x)
      (fun x => ∑ i, angularC e i (G i) x) := by
  intro s X Y h
  refine Eq.trans ?_ (trace_mix (R.basis e.1) (fun j k =>
    angularC e k (G j) (stateData (R.act X) (R.act Y) s)))
  exact sum_congr rfl fun i _ => Covariant.mixed (u i) v e i (q i) h

theorem laplacian (u : RealSource r f) (v : RealSource r g) (q : R.Covariant r f g) :
    R.Covariant r (fun x => ∑ i, angularC (R.edge e) i (angularC (R.edge e) i f) x)
      (fun x => ∑ i, angularC e i (angularC e i g) x) := by
  apply R.divergence e (fun i => u.angular (R.edge e) i) (fun i => v.angular e i)
  exact fun i _ _ _ h => q.angular u v h e i

theorem gradient (u : RealSource r f) (v : RealSource r g)
    (q : R.Covariant r f g) (m : RealSource r a) (n : RealSource r b)
    (p : R.Covariant r a b) :
    R.Covariant r
      (fun x => ∑ i, angularC (R.edge e) i f x * angularC (R.edge e) i a x)
      (fun x => ∑ i, angularC e i g x * angularC e i b x) := by
  intro s X Y h
  simp only [q.angular u v h e,p.angular m n h e]
  exact pair_mix ..

theorem covector (r : ℝ) (i : Fin 3) :
    R.Covariant r (momentumC r (R.edge e) i)
      (fun x => mix (R.basis e.1) i fun j => momentumC r e j x) := by
  intro s X Y h
  have eq (u v : ℍ) : ⟪u,v⟫ = ⟪R.link e u,R.link e v⟫ := (rotate_inner ..).symm
  have w : R.link e (actual Y (R.edge e)) = actual (R.act Y) e :=
    congrFun (R.transform_actual Y) e
  rw [momentumC_state h.toNear,eq,R.direction,w,← R.terminal h]
  simp only [inner_sum,real_inner_smul_right,Finset.mul_sum,Complex.ofReal_sum,
    mix,momentumC_state (R.tube h).toNear,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end FrameShift

end KSVacuum.Physical.MicroEuler
