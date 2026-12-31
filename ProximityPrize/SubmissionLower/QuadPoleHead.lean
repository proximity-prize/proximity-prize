import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.BigOperators
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial
variable{K:Type} [Field K]
def path(z:K)(U V:Polynomial K):Form K →+* Polynomial K:=
 eval₂Hom Polynomial.C ![Polynomial.X,U,V,Polynomial.C z]

def narrow(e:ℕ)(F:Form K):Prop:=
 ∀x∈F.support,x 3≤359∧x 1+x 2≤30+e+x 0

end Aster71.Plane.QuadTaylor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole
open MvPolynomial Finset
variable{K:Type} [Field K]
set_option maxHeartbeats 1600000
def narrow(e:ℕ)(F:Form K):Prop:=
 ∀x∈F.support,x 3≤444∧x 1+x 2≤30+e+x 0

/-- A chart uses one denominator for all coefficients on the chosen labels. -/
structure Chart(K:Type) [Field K] where
 labels:Finset K
 slope:K→K
 den:Pair K
 d:ℕ
 sdeg:den.degreeOf 0≤444
 vdeg:den.degreeOf 1≤d

namespace Chart
variable{c:Chart K}{f g:K→K}
 {a b u v r q p n m i j:ℕ}{S:Finset K}

def pt(c:Chart K)(z:K):= ![z,c.slope z]

def Can(c:Chart K)(r a b:ℕ)(f:K→K):Prop:=
 ∃R:Pair K,R.degreeOf 0≤r*444+a∧R.degreeOf 1≤r*c.d+b ∧
  ∀z∈c.labels,eval (c.pt z) R=eval (c.pt z) c.den^r*f z

theorem Can.like(h:c.Can r a b f)(he:∀z∈c.labels,f z=g z):c.Can r a b g:=by
 obtain⟨R,hs,hv,hR⟩:=h
 exact⟨R,hs,hv,fun z hz=>by rw[←he z hz,hR z hz]⟩

theorem Can.raise(h:c.Can r a b f)(hr:r≤q)(ha:a≤u)(hb:b≤v):
  c.Can q u v f:=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨c.den^(q-r)*R,?_,?_,?_⟩
 · refine(degreeOf_mul_le ..).trans (le_trans (Nat.add_le_add
     ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ c.sdeg)) hs) ?_)
   rw[←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
   omega
 · refine(degreeOf_mul_le ..).trans (le_trans (Nat.add_le_add
     ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ c.vdeg)) hv) ?_)
   rw[←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
   omega
 · intro z hz
   rw[map_mul,map_pow,hR z hz,←mul_assoc,←pow_add,Nat.sub_add_cancel hr]

theorem Can.prod(h:c.Can r a b f)(k:c.Can q u v g):
  c.Can (r+q) (a+u) (b+v) (fun z=>f z*g z):=by
 obtain⟨R,hs,hv,hR⟩:=h
 obtain⟨T,hs',hv',hT⟩:=k
 refine⟨R*T,(degreeOf_mul_le ..).trans ?_,(degreeOf_mul_le ..).trans ?_,?_⟩
 · rw[Nat.add_mul];omega
 · rw[Nat.add_mul];omega
 · intro z hz
   rw[map_mul,hR z hz,hT z hz,pow_add]
   ring

theorem Can.scale(h:c.Can r a b f)(t:K):c.Can r a b (fun z=>f z*t):=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨C t*R,(degreeOf_C_mul_le ..).trans hs,(degreeOf_C_mul_le ..).trans hv,?_⟩
 intro z hz
 rw[map_mul,eval_C,hR z hz]
 ring

theorem Can.sub(h:c.Can r a b f)(k:c.Can r a b g):
  c.Can r a b (fun z=>f z-g z):=by
 obtain⟨R,hs,hv,hR⟩:=h
 obtain⟨T,hs',hv',hT⟩:=k
 refine⟨R-T,(degreeOf_sub_le ..).trans (max_le hs hs'),
  (degreeOf_sub_le ..).trans (max_le hv hv'),?_⟩
 intro z hz
 rw[map_sub,hR z hz,hT z hz,mul_sub]

theorem can_zero(c:Chart K)(r a b:ℕ):c.Can r a b (fun _=>0):=
 ⟨0,by simp,by simp,by simp⟩

theorem can_sum{ι:Type}{t:Finset ι}{F:ι→K→K}
  (h:∀x∈t,c.Can r a b (F x)):
  c.Can r a b (fun z=> ∑x∈t,F x z):=by
 classical
 choose! R h₀ h₁ he using h
 refine⟨∑x∈t,R x,(degreeOf_sum_le ..).trans (Finset.sup_le h₀),
  (degreeOf_sum_le ..).trans (Finset.sup_le h₁),?_⟩
 intro z hz
 rw[map_sum,mul_sum]
 exact sum_congr rfl fun x hx=>he x hx z hz

def denom(i:ℕ):=2*i-1

def Series(c:Chart K)(n a b:ℕ)(F:K→ Polynomial K):Prop:=
 ∀i≤n,c.Can (denom i) a (i+b) (fun z=>(F z).coeff i)

variable{F G:K→ Polynomial K}

theorem Series.prod(h:c.Series n a b F)(k:c.Series n u v G):
  c.Series n (a+u) (b+v) (fun z=>F z*G z):=by
 intro i hi
 simp only[Polynomial.coeff_mul]
 refine can_sum (F:=fun (x:ℕ×ℕ) z=>(F z).coeff x.1*(G z).coeff x.2) ?_
 intro x hx
 have he:=Finset.mem_antidiagonal.mp hx
 exact((h x.1 (by omega)).prod (k x.2 (by omega))).raise
  (by unfold denom;omega) le_rfl (by omega)

theorem Series.const(h:c.Can 0 a b f):c.Series n a b (fun z=>Polynomial.C (f z)):=by
 rintro (_|i) _
 · simpa[denom] using h
 · simpa using can_zero c (denom (i+1)) a (i+1+b)

theorem Series.pow(h:c.Series n a b F)(q:ℕ):
  c.Series n (q*a) (q*b) (fun z=>F z^q):=by
 induction q with
 | zero=>
  have hh:c.Can 0 0 0 (fun _=>1):=⟨1,by simp,by simp,by simp⟩
  simpa using (Series.const (n:=n) hh)
 | succ q ih=>
  simpa only[pow_succ,Nat.succ_mul] using ih.prod h


theorem Series.shift(h:c.Series n a b F)(ha:a≤u)(hb:b≤v+q):
  c.Series n u v (fun z=>F z*Polynomial.X^q):=by
 intro i hi
 by_cases hq:q≤ i
 · simp only[Polynomial.coeff_mul_X_pow',if_pos hq]
   exact(h (i-q) (by omega)).raise (by unfold denom;omega) ha (by omega)
 · simp only[Polynomial.coeff_mul_X_pow',if_neg hq]
   exact can_zero ..

theorem Series.sum{ι:Type}{t:Finset ι}{R:ι→K→ Polynomial K}
  (h:∀x∈t,c.Series n a b (R x)):
  c.Series n a b (fun z=> ∑x∈t,R x z):=by
 intro i hi
 refine(can_sum (F:=fun x z=>(R x z).coeff i) (t:=t) (fun x hx=>h x hx i hi)).like ?_
 intro z hz
 rw[Polynomial.finsetSum_coeff]

theorem Series.path_eval{U V:K→ Polynomial K}{Q:Form K}{e:ℕ}
  (hU:c.Series n 0 1 U)(hV:c.Series n 0 1 V)
  (hd:c.d=30+e)(hQ:narrow e Q):
  c.Series n 444 c.d (fun z=>path z (U z) (V z) Q):=by
 have hlabel:c.Can 0 1 0 (fun z=>z):=
  ⟨X 0,by simp,by simp[degreeOf_X],by simp[pt]⟩
 have hC (a:K):c.Can 0 0 0 (fun _=>a):=⟨C a,by simp,by simp,by simp⟩
 rw[Q.as_sum]
 simp only[map_sum]
 refine Series.sum (R:=fun x z=>path z (U z) (V z) (monomial x (Q.coeff x))) ?_
 intro x hx
 obtain⟨hs,hv⟩:=hQ x hx
 have h:=((Series.const (n:=n) (hC (Q.coeff x))).prod
  (((hU.pow (x 1)).prod (hV.pow (x 2))).prod
   ((Series.const (n:=n) hlabel).pow (x 3))))
 convert h.shift (q:=x 0) (u:=444) (v:=c.d) (by omega) (by omega) using 1
 funext z
 simp only[path,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
 simp
<;>ring

theorem can_slope(c:Chart K):c.Can (denom 0) 0 (0+1) c.slope:=
 ⟨X 1,by simp[degreeOf_X],by simp,by simp[pt,denom]⟩

end Chart
namespace Chart
variable{c:Chart K}{f:K→K}{U V:K→ Polynomial K}{P Q:Form K}{e j n r b:ℕ}

/-- One division by the leading coefficient is paid for by increasing the exponent. -/
theorem Can.pivot(h:c.Can r 444 (b+c.d) (fun z=>eval (c.pt z) c.den*f z)):
  c.Can (r+1) 0 b f:=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨R,by rw[Nat.succ_mul];omega,by rw[Nat.succ_mul];omega,?_⟩
 intro z hz
 rw[hR z hz,pow_succ,mul_assoc]

theorem primitive(hV:c.Series n 0 1 V)
  (hu:∀z∈c.labels, ∀i≤n,(V z).coeff i=(U z).coeff i*((i:K)+1))
  (hc:∀i≤n,(i:K)+1≠0):c.Series n 0 1 U:=by
 intro i hi
 refine((hV i hi).scale (((i:K)+1)⁻¹)).like ?_
 intro z hz
 rw[hu z hz i hi,mul_inv_cancel_right₀ (hc i hi)]

theorem next_value(D A B:Polynomial K)(he:A*D.derivative=B)
  (hc:(j:K)+1≠0):
  (B.coeff j - ∑i∈range j,
   A.coeff (i+1)*D.derivative.coeff (j-(i+1)))*((j:K)+1)⁻¹ =
   A.coeff 0*D.coeff (j+1):=by
 rw[←he,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
  Finset.sum_range_succ',Nat.sub_zero,add_sub_cancel_left,Polynomial.coeff_derivative,
  ←mul_assoc,mul_inv_cancel_right₀ hc]

theorem derivative_series(hV:c.Series n 0 1 V)(hj:j<n):
  c.Can (denom (j+1)) 0 (j+1+1) (fun z=>(V z).derivative.coeff j):=by
 refine((hV (j+1) hj).scale ((j:K)+1)).like ?_
 intro z hz
 rw[Polynomial.coeff_derivative]

theorem solve_step
  (hV:c.Series j 0 1 V)(hU:c.Series j 0 1 U)(hd:c.d=30+e)
  (hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈c.labels,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hw:∀z∈c.labels,eval (c.pt z) c.den=(path z (U z) (V z) Q).coeff 0)
  (hnz:(j:K)+1≠0):
  c.Can (denom (j+1)) 0 (j+1+1) (fun z=>(V z).coeff (j+1)):=by
 have hA:=Series.path_eval hU hV hd hQ
 have hB:=Series.path_eval hU hV hd hP
 let F:=fun i z=>(path z (U z) (V z) Q).coeff (i+1) *
  (V z).derivative.coeff (j-(i+1))
 have hf:∀i∈range j,c.Can (2*j) 444 (j+1+1+c.d) (F i):=by
  intro i hi
  have hi':=mem_range.mp hi
  exact((hA (i+1) hi').prod (derivative_series hV (j:=j-(i+1)) (by omega))).raise
   (by unfold denom;omega) (by omega) (by omega)
 have hb:=(hB j le_rfl).raise (q:=2*j) (u:=444) (v:=j+1+1+c.d)
  (by unfold denom;omega) le_rfl (by omega)
 rw[show denom (j+1)=2*j+1 by unfold denom;omega]
 apply Can.pivot
 refine((hb.sub (can_sum hf)).scale (((j:K)+1)⁻¹)).like ?_
 intro z hz
 rw[hw z hz]
 exact next_value _ _ _ (he z hz) hnz

theorem solve
  (hd:c.d=30+e)(hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈c.labels,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hu:∀z∈c.labels, ∀i≤n,(V z).coeff i=(U z).coeff i*((i:K)+1))
  (hc:∀i≤n,(i:K)+1≠0)
  (hw:∀z∈c.labels,eval (c.pt z) c.den=(path z (U z) (V z) Q).coeff 0)
  (h₀:∀z∈c.labels,c.slope z=(V z).coeff 0):
  c.Series n 0 1 V:=by
 intro j hj
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  cases j with
  | zero=>exact(can_slope c).like h₀
  | succ j=>
   have hv:c.Series j 0 1 V:=fun i hi=>ih i (by omega) (by omega)
   have hU:c.Series j 0 1 U:=primitive hv (fun z hz i hi=>hu z hz i (by omega))
    (fun i hi=>hc i (by omega))
   exact solve_step hv hU hd hP hQ he hw (hc j (by omega))

theorem path_initial(z:K)(U V:Polynomial K)(Q:Form K)
  (hu:V.coeff 0=U.coeff 0):
  (path z U V Q).coeff 0=eval ![0,V.coeff 0,V.coeff 0,z] Q:=by
 induction Q using MvPolynomial.induction_on with
 | C x=>simp[path,eval₂Hom_C]
 | add x y hx hy=>rw[map_add,map_add,Polynomial.coeff_add,hx,hy]
 | mul_X x i hx=>
  rw[map_mul,Polynomial.mul_coeff_zero,hx,map_mul,eval_X,path,eval₂Hom_X']
  fin_cases i<;>simp[hu]

end Chart

theorem recurrence_packet(n e:ℕ)(Λ:Finset K)(U V:K→ Polynomial K)(P Q:Form K)
  (hfac:∀j≤n+1,(j.factorial:K)≠0)
  (hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈Λ,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hu:∀z∈Λ, ∀j≤n,(V z).coeff j=(U z).coeff j*((j:K)+1))
  (hr:∀z∈Λ,eval ![0,(V z).coeff 0,(V z).coeff 0,z] Q≠0):
  ∃W:Pair K, ∃R:ℕ→ Pair K,
   W.degreeOf 0≤2*n*444∧W.degreeOf 1≤n*(61+2*e) ∧
   (∀j<n,(R j).degreeOf 0≤2*n*444∧(R j).degreeOf 1≤n*(61+2*e)) ∧
   ∀z∈Λ,eval ![z,(V z).coeff 0] W≠0 ∧
    ∀j<n,eval ![z,(V z).coeff 0] (R j) =
     eval ![z,(V z).coeff 0] W*(V z).coeff j:=by
 classical
 have hc (j:ℕ) (h:j≤n):(j:K)+1≠0:=by
  have ht:=hfac (j+1) (by omega)
  rw[Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ht
  exact left_ne_zero_of_mul ht
 let x:=fun z=>(V z).coeff 0
 let c₀:Chart K:=⟨Λ,x,1,30+e,by simp,by simp⟩
 have hv:c₀.Series 0 0 1 V:=by
  intro i hi
  obtain rfl:i=0:=by omega
  exact c₀.can_slope
 have hU:c₀.Series 0 0 1 U:=
  Chart.primitive hv (fun z hz j hj=>hu z hz j (by omega)) (fun j hj=>hc j (by omega))
 obtain⟨D,hD₀,hD₁,hD⟩:=Chart.Series.path_eval hU hv (e:=e) rfl hQ 0 le_rfl
 simp only[Chart.denom,Nat.mul_zero,Nat.zero_mul,Nat.zero_sub,Nat.zero_add,pow_zero,one_mul] at hD₀ hD₁ hD
 let c:Chart K:=⟨Λ,x,D,30+e,hD₀,hD₁⟩
 have hinit (z:K) (hz:z∈Λ):eval ![z,x z] D≠0:=by
  have hu₀:(V z).coeff 0=(U z).coeff 0:=by simpa using hu z hz 0 (Nat.zero_le _)
  exact ne_of_eq_of_ne ((hD z hz).trans (Chart.path_initial z (U z) (V z) Q hu₀)) (hr z hz)
 have hV:c.Series n 0 1 V:=
  Chart.solve (e:=e) rfl hP hQ he hu hc hD (fun _ _=>rfl)
 have hR:∀j<n,c.Can (2*n) 0 n (fun z=>(V z).coeff j):=by
  intro j hj
  exact(hV j hj.le).raise (by unfold Chart.denom;omega) le_rfl hj
 choose! R h₀ h₁ h₂ using hR
 have hd:2*n*c.d+n=n*(61+2*e):=by
  change 2*n*(30+e)+n=_
  ring
 refine⟨D^(2*n),R,(degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hD₀),?_,?_,?_⟩
 · rw[←hd]
   exact(degreeOf_pow_le ..).trans
    ((Nat.mul_le_mul_left _ hD₁).trans (Nat.le_add_right _ _))
 · intro j hj
   rw[←hd]
   exact⟨by simpa using h₀ j hj,h₁ j hj⟩
 intro z hz
 rw[map_pow]
 exact⟨pow_ne_zero _ (hinit z hz),fun j hj=>h₂ j hj z hz⟩

end Aster71.Plane.QuadTaylor.Pole
end
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private def lead(Q:Form k)(i:ℕ):Polynomial k:=
 ∑t∈Q.support,if t 0=0∧t 1=i then pc (Q.coeff t)*px^t 3 else 0

private theorem lead_width{e:ℕ}{Q:Form k}(hQ:narrow e Q)(i:ℕ):
  (lead Q i).natDegree≤444:=by
 unfold lead
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t ht=> ?_)
 split
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add]
   exact(hQ t ht).1
 · simp

private theorem lead_ne{Q:Form k}{t:Fin 4 →₀ ℕ}(ht:t∈Q.support)
  (ht₀:t 0=0)(h₂:degreeOf 2 Q=0):lead Q (t 1)≠0:=by
 have hh:(lead Q (t 1)).coeff (t 3)=Q.coeff t:=by
  unfold lead
  rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem t ht]
  · simp[ht₀,Polynomial.coeff_C_mul_X_pow]
  intro u hu hu'
  split
  · next h=>
    have hs:t 3≠u 3:=by
     intro he
     have ht₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 ht).trans h₂.le)
     have hu₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hu).trans h₂.le)
     apply hu'
     ext i
     fin_cases i
     · exact h.1.trans ht₀.symm
     · exact h.2
     · exact hu₂.trans ht₂.symm
     · exact he.symm
    rw[Polynomial.coeff_C_mul_X_pow,if_neg hs]
  · simp
 intro hz
 rw[hz,Polynomial.coeff_zero] at hh
 exact(mem_support_iff.mp ht) hh.symm

private theorem lead_eval{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:∀i∈Q.support,i 1≤e+i 0)(h₂:degreeOf 2 Q=0)(x z:k):
  (lead Q 2).eval z*x^2+(lead Q 1).eval z*x+(lead Q 0).eval z =
   eval ![0,x,x,z] Q:=by
 conv_rhs=>rw[Q.as_sum,map_sum]
 simp only[lead,Polynomial.eval_finsetSum,Finset.sum_mul,←Finset.sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have ht₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 ht).trans h₂.le)
 by_cases ht₀:t 0=0
 · have h:=hdepth _ ht
   have h₁:t 1=0∨t 1=1∨t 1=2:=by omega
   rcases h₁ with h₁|h₁|h₁ <;>
    simp[ht₀,h₁,ht₂,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four]<;>ring
 · simp[ht₀,ht₂,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,zero_pow ht₀]

theorem quadratic{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:∀i∈Q.support,i 1≤e+i 0)(h₂:degreeOf 2 Q=0)(h₀:¬ X 0∣Q):
  ∃A B C:Polynomial k,A.natDegree≤444∧B.natDegree≤444∧C.natDegree≤444 ∧
   (A≠0∨B≠0∨C≠0) ∧
   ∀x z:k,A.eval z*x^2+B.eval z*x+C.eval z=eval ![0,x,x,z] Q:=by
 refine⟨lead Q 2,lead Q 1,lead Q 0,lead_width hQ _,lead_width hQ _,lead_width hQ _,?_,
  lead_eval he hQ hdepth h₂⟩
 have hex:∃t∈Q.support,t 0=0:=by
  by_contra! hn
  apply h₀
  rw[Q.as_sum]
  exact dvd_sum fun t ht=>X_dvd_monomial.mpr (Or.inr (hn t ht))
 obtain⟨t,ht,ht₀⟩:=hex
 have hw:=hdepth _ ht
 have h₁:t 1=0∨t 1=1∨t 1=2:=by omega
 have hn:=lead_ne ht ht₀ h₂
 rcases h₁ with h|h|h<;>rw[h] at hn
 · exact Or.inr (Or.inr hn)
 · exact Or.inr (Or.inl hn)
 · exact Or.inl hn

end Aster71.Plane.QuadTaylor.Pole
end
