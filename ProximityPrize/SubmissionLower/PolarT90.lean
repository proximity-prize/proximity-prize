import ProximityPrize.SubmissionLower.PolarSlope90
import ProximityPrize.SubmissionLower.PolarRank90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX Jet)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (SectionField sliceParameter)
open K1_14_2_2_2_4
open MvPolynomial
variable {I : Ideal Ambient}
variable {A : Type} [CommRing A] {σ : Type}

def bracket (i j:σ) (P:MvPolynomial σ A) : MvPolynomial σ A →+ MvPolynomial σ A where
  toFun Q := pderiv i P * pderiv j Q - pderiv j P * pderiv i Q
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [map_add]
    ring
theorem bracket_leib (i j:σ) (P x y:MvPolynomial σ A) :
    bracket i j P (x*y)=bracket i j P x * y + x * bracket i j P y:=by
  simp only [bracket,AddMonoidHom.coe_mk,ZeroHom.coe_mk,pderiv_mul]
  ring

@[simp] theorem bracket_self (i j:σ) (P:MvPolynomial σ A) : bracket i j P P=0:=by
  exact sub_eq_zero.mpr (mul_comm (pderiv i P) (pderiv j P))

lemma bracket_c (i j:σ) (P Q:MvPolynomial σ A) (a:A) :
    bracket i j P (MvPolynomial.C a*Q)=MvPolynomial.C a*bracket i j P Q:=by
  simp only [bracket,AddMonoidHom.coe_mk,ZeroHom.coe_mk,pderiv_C_mul]
  ring
lemma pm_pd3 (A : Ambient) : pderiv 1 (pm A) = pm (pderiv 3 A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hp]
    fin_cases i <;> simp [pderiv_X,Pi.single_apply,Fin.ext_iff]

lemma pm_pd0 (A : Ambient) : pderiv 0 (pm A) =
    pm (pderiv 1 A)-MvPolynomial.C (sliceParameter 0)*pm (pderiv 0 A) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]; ring
  | mul_X p i hp =>
    rw [map_mul,pderiv_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,map_add,map_mul,map_mul,hp]
    fin_cases i <;> simp [pderiv_X,Pi.single_apply,Fin.ext_iff] <;> ring

def tD (P:Ambient) := bracket (0:Fin 2) 1 (pm P)

lemma tD_pm (P Q:Ambient) :
    tD P (pm Q) = pm (bracket 1 3 P Q) - MvPolynomial.C (sliceParameter 0) * pm (bracket 0 3 P Q) := by
  simp only [tD,bracket, AddMonoidHom.coe_mk, ZeroHom.coe_mk,pm_pd3,pm_pd0,map_sub,map_mul]
  ring

lemma tD_zero {P X0:Ambient} (e0:pderiv 0 X0=0) (e1:pderiv 1 X0=0)
    (hi:I.IsPrime) (ht:(subplane I).IsPrime) (h3:pderiv 3 X0∉I)
    (h:pderiv 0 P∉I∨pderiv 1 P∉I) : tD P (pm X0)∉subplane I := by
  intro bad
  letI:=hi
  letI:=ht
  rw [tD_pm] at bad
  obtain ⟨a,b⟩:=separate bad
  simp [bracket,e0,e1] at a b
  exact h.elim (fun x => x ((hi.mem_or_mem a).resolve_right h3))
    (fun x => x ((hi.mem_or_mem b).resolve_right h3))
def rho (P : Ambient) (w:List Bool) (Q:Ambient) : Ambient :=
  w.foldl (fun R h => bracket (if h then 1 else 0) 3 P R) Q

lemma tD_C (P:Ambient) (x:PP) (c:SectionField) (n:ℕ) :
   (tD P:PP→PP)^[n] (MvPolynomial.C c*x) =
     MvPolynomial.C c * (tD P:PP→PP)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact bracket_c _ _ _ _ _
lemma pole_sub (D:PP→+PP) (n:ℕ) (u v:PP) :
    (D:PP→PP)^[n] (u-v) = (D:PP→PP)^[n] u - (D:PP→PP)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih,map_sub]
lemma tD_kill {P Q:Ambient} {n:ℕ} (h:∀w:List Bool,w.length=n → rho P w Q∈I) :
    (tD P:PP→PP)^[n] (pm Q) ∈ subplane I := by
  induction n generalizing Q with
  | zero => exact Ideal.mem_map_of_mem pm (h [] rfl)
  | succ n ih =>
    have u := ih (Q:=bracket 1 3 P Q) (fun w e => h (true::w) (by simp [e]))
    have v := ih (Q:=bracket 0 3 P Q) (fun w e => h (false::w) (by simp [e]))
    rw [Function.iterate_succ_apply,tD_pm,pole_sub,tD_C]
    exact (subplane I).sub_mem u ((subplane I).mul_mem_left _ v)

end Band78A1.Chart90
end

