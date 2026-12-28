import KSVacuum.TreeEmbedding
import KSVacuum.TensorError

/-!
# Undoing tree gauge on arbitrary Haar waves and converted amplitudes
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Initialization

variable {ι β : Type} [Fintype ι] [Fintype β]

open Poly Test
variable {N n k : ℕ} (hn : 0 < N)

def unfix : Joint (Free N) →ₗᵢ[ℂ] Hilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (tree_law hn)

theorem unfix_tensor (f : Free N → Single) :
    ⇑(unfix hn (tensor f)) =ᵐ[law N] fun U => ∏ i, f i (Haar.fix hn U i) :=
  by
    have a := Lp.coeFn_compMeasurePreserving (tensor f) (tree_law hn)
    have b := (tree_law hn).quasiMeasurePreserving.ae_eq_comp (tensor_ae f)
    filter_upwards [a,b] with U h k
    exact h.trans k

theorem unfix_wave (f : Free N → Functions₁) :
    unfix hn (tensor (fun i => toWave (f i))) =
      wave N (∏ i, substitute (residual hn i) (f i)) := by
  have t (i : Free N) : ∀ᵐ U ∂law N, toWave (f i) (Haar.fix hn U i) = f i (Haar.fix hn U i) :=
    ((measurePreserving_eval (fun _ : Free N => probability) i).comp
      (tree_law hn)).quasiMeasurePreserving.ae_eq_comp
        (show ⇑(toWave (f i)) =ᵐ[probability] f i from ContinuousMap.coeFn_toLp _ _)
  apply Lp.ext
  filter_upwards [unfix_tensor hn (fun i => toWave (f i)),(ae_all_iff.mpr t),
    wave_value (∏ i, substitute (residual hn i) (f i))] with U a b c
  rw [a,c,prod_apply]
  refine prod_congr rfl fun i _ => ?_
  exact (b i).trans (congrArg (f i) (residual_eval hn i U).symm)

theorem unfix_padded {f : Free N → Single} (h : ∀ i, f i ∈ subspace n) :
    unfix hn (tensor f) ∈ space N (padding N n) := by
  choose g hg he using fun i => (show ∃ g ∈ polys n, toWave g = f i from h i)
  rw [show f = (fun i => toWave (g i)) from (funext he).symm,unfix_wave]
  apply of_cut
  have p := cut_product univ _ _ fun i => (residual_degree hn i).substitution (hg i)
  simpa only [sum_const,card_univ,free_count hn,smul_eq_mul,padding] using p

def convert (F : EuclideanSpace ℂ β →ₗᵢ[ℂ] subspace n) : LocalMap β :=
  (subspace n).subtypeₗᵢ.comp F

def treeOutput (hd : padding N n ≤ k) (F : EuclideanSpace ℂ β →ₗᵢ[ℂ] subspace n)
    (v : EuclideanSpace ℂ (Free N → β)) : band hn .full k :=
  let w := unfix hn (assemble (fun _ => convert F) v)
  have h : w ∈ space N k := by
    unfold w assemble
    rw [map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul]
    apply Submodule.smul_mem
    exact mono hd (unfix_padded hn (n := n) (f := fun i => (F
      (EuclideanSpace.basisFun β ℂ (a i))).val) (fun i => Subtype.property _))
  ⟨w,h,smooth_of_mem hn h⟩

theorem tree_norm (hd : padding N n ≤ k) (F : EuclideanSpace ℂ β →ₗᵢ[ℂ] subspace n)
    (v : EuclideanSpace ℂ (Free N → β)) : ‖treeOutput hn hd F v‖ = ‖v‖ := by
  change ‖unfix hn (assemble (fun _ => convert F) v)‖ = _
  rw [LinearIsometry.norm_map,assemble_norm]

end KSVacuum.Physical.Tensor
