import KSVacuum.LocalEntries

/-!
# Factoring out inactive Haar variables

Only the active integral remains when the spectator labels agree.
A mismatch on any other link makes the whole entry vanish.
-/

noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate Classical
namespace KSVacuum.Physical.Tensor
open Haar

variable {N n : ℕ} (s : Finset (Edge N))

abbrev On (s : Finset (Edge N)) := {e // e ∈ s} → GroupQ
abbrev Off (s : Finset (Edge N)) := {e // e ∉ s} → GroupQ

def coordinates : Config N ≃ᵐ On s × Off s :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => GroupQ) (· ∈ s)

abbrev marginal (I : Type) [Fintype I] := Haar.product probability I

abbrev selectedType (p : Edge N → Prop) [DecidablePred p] : Fintype (Subtype p) := inferInstance

theorem separate (p : Edge N → Prop) [DecidablePred p]
    (i : Fintype (Subtype p)) (j : Fintype {e // ¬p e}) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => GroupQ) p)
      (law N) ((@marginal _ i).prod (@marginal _ j)) := by
  rw [show i = selectedType p from Subsingleton.elim _ _,
    show j = selectedType (fun e => ¬p e) from Subsingleton.elim _ _]
  exact measurePreserving_piEquivPiSubtypeProd (fun _ : Edge N => probability) p

theorem factor (g : On s → ℂ) (h : Off s → ℂ) :
    ∫ U, g (fun e => U e) * h (fun e => U e) ∂law N =
      (∫ u, g u ∂Haar.product probability {e // e ∈ s}) *
      (∫ v, h v ∂Haar.product probability {e // e ∉ s}) := by
  let μ := Haar.product probability {e // e ∈ s}
  let ν := Haar.product probability {e // e ∉ s}
  have hp : MeasurePreserving (coordinates s) (law N) (μ.prod ν) :=
    separate (· ∈ s) inferInstance inferInstance
  exact (hp.integral_comp (coordinates s).measurableEmbedding
    (fun z => g z.1 * h z.2)).trans (integral_prod_mul (μ := μ) (ν := ν) g h)

def rest (r t : Outside s n) (u : Off s) :=
  ∏ e, phi (t e) (u e) * conj (phi (r e) (u e))

theorem delta (r t : Outside s n) :
    ∫ u, rest s r t u ∂Haar.product probability {e // e ∉ s} =
      if r = t then 1 else 0 := by
  let g (e : {e // e ∉ s}) (q : GroupQ) := phi (t e) q * conj (phi (r e) q)
  unfold rest
  rw [integral_fintype_prod_eq_prod (E := fun _ : {e // e ∉ s} => GroupQ) g]
  change ∏ e, (∫ q, phi (t e) q * conj (phi (r e) q) ∂probability) = _
  simp_rw [phi_ortho]
  by_cases h : r = t
  · simp [h]
  obtain ⟨e,he⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ e) (ite_eq_right he)

def Depends (s : Finset (Edge N)) (f : Config N → ℂ) : Prop :=
  ∀ U V, (∀ e ∈ s, U e = V e) → f U = f V

theorem supported_factor {f : Config N → ℂ} (hf : Depends s f) (r t : Outside s n) :
    ∫ U, f U * rest s r t (fun e => U e) ∂law N =
      if r = t then ∫ U, f U ∂law N else 0 := by
  let g (u : On s) := f ((coordinates s).symm (u,1))
  have eq (U : Config N) : f U = g (fun e => U e) := by
    apply hf
    intro e he
    exact (congrFun (congrArg Prod.fst ((coordinates s).apply_symm_apply
      ((fun a => U a),1))) ⟨e,he⟩).symm
  have same : ∫ U, f U ∂law N = ∫ u, g u ∂Haar.product probability {e // e ∈ s} := by
    calc
      _ = ∫ U, g (fun e => U e) * (fun _ : Off s => (1:ℂ)) (fun e => U e) ∂law N := by
        simp_rw [eq,mul_one]
      _ = _ := (factor s g (fun _ => 1)).trans (by simp)
  rw [same]
  simp_rw [eq]
  rw [factor,delta]
  split <;> simp

end KSVacuum.Physical.Tensor
