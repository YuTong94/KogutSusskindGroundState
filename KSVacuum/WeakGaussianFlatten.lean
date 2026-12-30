import KSVacuum.WeakGaussianBlocks

/-!
# Exact product volume under grouping into retained and interior planes
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator

theorem curry_volume (I J X : Type) [Fintype I] [Fintype J] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (MeasurableEquiv.curry I J X) volume volume := by
  suffices h : MeasurePreserving (MeasurableEquiv.curry I J X).symm volume volume from
    h.symm (MeasurableEquiv.curry I J X).symm
  refine ⟨(MeasurableEquiv.curry I J X).symm.measurable,?_⟩
  refine (Measure.pi_eq (fun s _ => ?_)).symm
  have e : (MeasurableEquiv.curry I J X).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left]
    exact ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply,e,Fintype.prod_prod_type]
  change Measure.pi (fun _ : I => (volume : Measure (J → X))) _ = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun _ _ => Measure.pi_pi ..

def grouped (N n k : ℕ) : (Fin (n*(k+1)) → Mesh.Vector N) ≃ᵐ Split N n k :=
  (MeasurableEquiv.piCongrLeft (fun _ => Mesh.Vector N)
    (finProdFinEquiv : Fin n × Fin (k+1) ≃ Fin (n*(k+1)))).symm.trans
    ((MeasurableEquiv.curry (Fin n) (Fin (k+1)) (Mesh.Vector N)).trans
      ((MeasurableEquiv.piCongrRight (fun _ : Fin n =>
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Mesh.Vector N) 0)).trans
        (MeasurableEquiv.arrowProdEquivProdArrow (Mesh.Vector N)
          (Fin k → Mesh.Vector N) (Fin n))))

theorem grouped_volume (N n k : ℕ) :
    MeasurePreserving (grouped N n k) volume volume := by
  let e := (finProdFinEquiv : Fin n × Fin (k+1) ≃ Fin (n*(k+1)))
  have a := (volume_measurePreserving_piCongrLeft (fun _ => Mesh.Vector N) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => Mesh.Vector N) e)
  have b := (curry_volume (Fin n) (Fin (k+1)) (Mesh.Vector N)).comp a
  have c := (measurePreserving_pi _ _ (fun _ : Fin n =>
    volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Mesh.Vector N) 0)).comp b
  exact (measurePreserving_arrowProdEquivProdArrow (Mesh.Vector N) (Fin k → Mesh.Vector N)
    (Fin n) (fun _ => volume) (fun _ => volume)).comp c

variable {N n k : ℕ} (z : Fin (n*(k+1)) → Mesh.Vector N)

theorem grouped_head (i : Fin n) :
    (grouped N n k z).1 i = z (finProdFinEquiv (i,0)) := rfl

theorem grouped_tail (i : Fin n) (j : Fin k) :
    (grouped N n k z).2 i j = z (finProdFinEquiv (i,j.succ)) := by
  change z (finProdFinEquiv (i,(0 : Fin (k+1)).succAbove j)) = _
  rw [Fin.zero_succAbove]

end KSVacuum.Weak.Gaussian
