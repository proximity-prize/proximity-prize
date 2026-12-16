import ProximityPrize.SubmissionLower.TarSpace90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
variable {n : ℕ} {u : Type*} [Fintype u] {v:u→Fin n→ L} {e m g : ℕ}

def tape (w:Fin m → tspace v e) (a:u) : L[X] :=
  ∑ i:Fin m, Polynomial.monomial i ((w i).val a)
@[simp] theorem tape_coeff (w:Fin m → tspace v e) (a:u) (i:Fin m) :
    (tape w a).coeff i = (w i).val a := by
  rw [tape,Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial,Finsupp.single_apply]
  · intro j _ h
    have ne : (j:ℕ)≠i.val := fun e => h (Fin.ext e)
    simp [Polynomial.coeff_monomial,ne,Finsupp.single_apply]
  · simp
theorem tape_coeff_mem (w:Fin m → tspace v e) (j:ℕ) :
    (fun a=>(tape w a).coeff j)∈tspace v e := by
  by_cases h : j<m
  · have eq : (fun a=>(tape w a).coeff j)= (w ⟨j,h⟩).val :=
      funext fun a=>tape_coeff w a ⟨j,h⟩
    exact eq.symm ▸ (w ⟨j,h⟩).property
  have eq : (fun a=>(tape w a).coeff j)=0 := by
    funext a
    have ne (i:Fin m) : i.val ≠ j := by omega
    simp [tape,finsetSum_coeff,coeff_monomial,ne]
  rw [eq]
  exact Submodule.zero_mem _
theorem tape_mul (w:Fin m → tspace v e) (F:u→ L[X])
    (hf:∀j,(fun a=>(F a).coeff j)∈tspace v 1) (j:ℕ) :
    (fun a=>(tape w a * F a).coeff j)∈tspace v (e+1) := by
  rw [show (fun a=>(tape w a * F a).coeff j) =
    ∑ i∈antidiagonal j,(fun a=>(tape w a).coeff i.1) * (fun a=>(F a).coeff i.2) by
      funext a
      simp only [coeff_mul,Finset.sum_apply,Pi.mul_apply]]
  exact Submodule.sum_mem _ fun i _=> tspace_mul (tape_coeff_mem w _) (hf _)

def tapeMap (F:u→ L[X]) (hf:∀j,(fun a=>(F a).coeff j)∈tspace v 1) (j:ℕ) :
    (Fin m→tspace v e) →ₗ[L] tspace v (e+1) where
  toFun w := ⟨_, tape_mul w F hf j⟩
  map_add' w q := by
    apply Subtype.ext
    funext a
    change (tape (w+q) a * _).coeff _= (tape w a*F a).coeff j+(tape q a*F a).coeff j
    simp only [tape, Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib, add_mul,coeff_add]
  map_smul' c w := by
    apply Subtype.ext
    funext a
    have eq : tape (c • w) a = c • tape w a := by
      simp only [tape,Pi.smul_apply,Submodule.coe_smul,smul_sum]
      exact sum_congr rfl fun i _ => (Polynomial.monomial i).map_smul c ((w i).val a)
    change (tape (c • w) a * F a).coeff j=c • ((tape w a*F a).coeff j)
    rw [eq, smul_mul_assoc,Polynomial.coeff_smul]
end Band78A1.Chart90
end

