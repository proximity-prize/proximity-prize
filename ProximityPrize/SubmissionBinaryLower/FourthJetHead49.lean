import ProximityPrize.SubmissionBinaryLower.FourthJetFork49
import ProximityPrize.SubmissionBinaryLower.FourthJetFirst49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B:ℕ}
def Prim (g:Curve L) := residue g.f≠0 ∨ residue g.h≠0

theorem small_a (g:Curve L) : 1<(rootMultiplicity 0 g.a) → g.a.derivative.eval 0=0:=by
  intro hi
  have an:g.a≠0 := by intro z;simp [z] at hi
  have h := ((cut_ord an).mpr (show 2≤_ from hi)).deriv
  obtain ⟨q,hq⟩:=h
  rw [hq,eval_mul,eval_pow,eval_X];simp

def firstCap (g:Curve L) : ℕ := if 1< rootMultiplicity 0 g.a then 4 else 5
theorem head_poly_plus (g:Curve L) (hp:g.Prim) :
    ∃p:L[X],p≠0 ∧ p.natDegree≤ g.firstCap ∧ (p=residue g.f ∨ p=residue g.h) ∧ ∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p := by
  rcases hp with h|h
  · refine ⟨_,h,?_,Or.inl rfl,fun s=>s.first_f⟩
    simp only [firstCap,residue,f,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
        Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
    split_ifs with high
    · simp only [g.small_a high,C_0,zero_mul,zero_add]
      compute_degree!
    · compute_degree!
  · refine ⟨_,h,?_,Or.inr rfl,fun s=>s.first_h⟩
    have d: (residue g.h).natDegree≤4:=by
      simp only [residue,Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
          Polynomial.map_C,Polynomial.map_X,coe_evalRingHom]
      compute_degree!
    exact d.trans (by unfold firstCap;split_ifs <;> decide)

theorem head_poly (g:Curve L) (hp:g.Prim) :
    ∃p:L[X],p≠0 ∧ p.natDegree≤ g.firstCap ∧ ∀ {B:ℕ} (s:g.Sect B),(X-C (s.P.eval 0))^s.m 0∣p :=by
  obtain ⟨p,h,d,_,s⟩:=g.head_poly_plus hp
  exact ⟨p,h,d,s⟩

namespace Sect
variable (s t:g.Sect B)
def key (s:g.Sect B) (j:ℕ) := List.ofFn (fun k:Fin (j+1)=>s.P.coeff k.val)
@[simp] theorem key_len (j:ℕ) : (s.key j).length=j+1 := by simp [key]
theorem key0 : s.key 0=[s.P.eval 0]:=by simp [key,List.ofFn_succ,coeff_zero_eq_eval_zero]

theorem keyeq (j:ℕ) : s.key j=t.key j ↔ cut (s.P+t.P) (j+1):=by
  rw [cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
  constructor
  · intro z k hk
    rw [coeff_sub,sub_eq_zero]
    have a:=congrArg (fun l:List L=>l[k]?) z
    simpa [-List.ofFn_succ,key,hk] using a
  intro h
  apply congrArg List.ofFn
  funext k
  have e:=h k.val k.isLt
  rwa [coeff_sub,sub_eq_zero] at e

theorem key_iff (j:ℕ) : keyMatches (s.key j) t.P ↔ t.key j=s.key j := by
  rw [t.keyeq,cut,←CharTwo.sub_eq_add,X_pow_dvd_iff]
  constructor
  · intro h k hk
    rw [coeff_sub,sub_eq_zero]
    simpa [-List.ofFn_succ,key] using h ⟨k,by rw [key_len];exact hk⟩
  intro h i
  have e:=h i.val (by simpa only [key_len] using i.isLt)
  rw [coeff_sub,sub_eq_zero] at e
  exact e.trans (List.get_ofFn (fun k:Fin (j+1)=>s.P.coeff k.val) i).symm

theorem same_m {j:ℕ} (h:s.key j=t.key j) : s.m j=t.m j := by
  have v:=(s.keyeq t j).mp h
  rw [m,m,s.same t (j+1) v,s.same t j (v.down (by omega))]

theorem head_sum (hp:g.Prim) (S:Finset (g.Sect B))
    (inj:Set.InjOn (fun s:g.Sect B=>s.key 0) ↑S) :
    (∑s∈S,s.m 0)≤ g.firstCap := by
  obtain ⟨p,hp,hc,h⟩:=g.head_poly hp
  have dvd:(∏s∈S,(X-C (s.P.eval 0))^s.m 0)∣p:=by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj ne
      refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ?_))).pow
      intro e
      exact ne (inj hi hj (by simp [key0,e]))
    exact fun s _=>h s
  have d:=(natDegree_le_of_dvd dvd hp).trans hc
  rw [natDegree_prod _ _ (fun s _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d

theorem le_first (hp:g.Prim) : s.m 0 ≤5 := by
  have t:=head_sum hp {s} (by simp)
  simp only [Finset.sum_singleton] at t
  exact t.trans (by unfold firstCap;split_ifs <;> decide)

theorem growth (hp:g.Prim) (j:ℕ) : s.M j ≤ 4*j+1 := by
  induction j with
  | zero=>simp
  | succ j ih=>
    by_cases z:j=0
    · have h:=s.le_first hp
      rw [z,←s.step,zero];omega
    have a:=s.ca (j+1);have b:=s.cb (j+1);have e:=s.ce (j+1)
    have d:=s.cd (j+1);have r:=s.leR (j+1)
    have h0:s.M j = min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))) :=
      ite_eq_right z
    omega
end Sect
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
