import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import ProximityPrize.SubmissionLower.ContactFactor
import ProximityPrize.SubmissionLower.ContactQuadratic
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
noncomputable section
namespace a6D.adI.Syl
section
open Polynomial Finset
variable{K:Type*} [Field K]
variable{R P:K[X][X]}{e q r d s:ℕ}
def cone(m n:ℕ):ℕ:= ∑i:Fin m,(n-i.val)
theorem dWu(m n:ℕ):
  2*cone m n+(n-m)*(n-m+1)=n*(n+1):=by
 induction m with
 | zero=>simp[cone]
 | succ m ih=>
  have h:cone (m+1) n=cone m n+(n-m):=by
   simp[cone,Fin.sum_univ_castSucc]
  rw[h]
  by_cases hm:m<n
  · rw[show n-m=n-(m+1)+1 by omega] at ih ⊢
    rw[←ih]
    ring
  · simp only[show n-m=0 by omega,show n-(m+1)=0 by omega] at ih ⊢
    omega
theorem dWv(hr:r≤e):
  r*d+(cone e r+cone q d)≤cone (e+q) (r+d):=by
 have h₁:=dWu e r
 have h₂:=dWu q d
 have h₃:=dWu (e+q) (r+d)
 rw[show r-e=0 by omega] at h₁
 have h₄:(r+d-(e+q))*(r+d-(e+q)+1)≤(d-q)*(d-q+1):=
  Nat.mul_le_mul (by omega) (by omega)
 nlinarith
def agv(A:K[X][X])(m:ℕ):Prop:=
 ∀j:ℕ,(X:K[X])^(m-j)∣A.coeff j
def amv(e q r d:ℕ)(i:Fin (e+q)):ℕ:=
 i.addCases (fun j=>r-j.val) (fun j=>d-j.val)
theorem dWz:
  ∑i:Fin (e+q),amv e q r d i=cone e r+cone q d:=by
 rw[Fin.sum_univ_add]
 simp only[amv,Fin.addCases_left,Fin.addCases_right,cone]
theorem entry(hR:agv R r)(hP:agv P d)(i j:Fin (e+q)):
  (X:K[X])^(r+d-i.val-amv e q r d j)∣sylvester R P e q i j:=by
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,amv,Fin.addCases_left]
  split
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hP _)
  · exact dvd_zero _
 | right j=>
  simp only[sylvester,Matrix.of_apply,amv,Fin.addCases_right]
  split
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hR _)
  · exact dvd_zero _
theorem dWX(hr:r≤e)(hR:agv R r)(hP:agv P d):
  (X:K[X])^(r*d)∣resultant R P e q:=by
 rw[resultant,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 let a (i:Fin (e+q)):=r+d-(σ i).val-amv e q r d i
 have h:cone (e+q) (r+d)≤(∑i:Fin (e+q),a i)+cone e r+cone q d:=by
  rw[add_assoc,←dWz,←Finset.sum_add_distrib]
  unfold cone
  rw[←Equiv.sum_comp σ]
  apply Finset.sum_le_sum
  intro i hi
  dsimp only[a]
  omega
 have hd:r*d≤ ∑i:Fin (e+q),a i:=by
  have hh:=(dWv (q:=q) (d:=d) hr).trans h
  omega
 refine dvd_trans (pow_dvd_pow _ hd) ?_
 rw[←Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>entry hR hP (σ i) i)
def atw(A:K[X][X])(k B:ℕ):Prop:=
 ∀j:ℕ,A.coeff j≠0→(A.coeff j).natDegree+j*k≤B
def dWr(e q k x H:ℕ)(j:Fin (e+q)):ℕ:=
 j.val*k+j.addCases (fun _=>q*k+x) (fun _=>H)
theorem dWs(k x H:ℕ):
  ∑i:Fin (e+q),dWr e q k x H i =
   (∑i:Fin (e+q),i.val*k)+(e*(q*k+x)+q*H):=by
 unfold dWr
 rw[Finset.sum_add_distrib]
 congr 1
 rw[Fin.sum_univ_add]
 simp[Fin.addCases_left,Fin.addCases_right]
theorem dWF{k x H:ℕ}
  (hR:atw R k (e*k+H))(hP:atw P k (q*k+x))(i j:Fin (e+q))
  (hn:sylvester R P e q i j≠0):
  (sylvester R P e q i j).natDegree+i.val*k≤dWr e q k x H j:=by
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,dWr,Fin.addCases_left,Fin.val_castAdd] at *
  split at hn
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    rw[if_pos h]
    have hd:=hP _ hn
    rw[Nat.sub_mul] at hd
    have hm:=Nat.mul_le_mul_right k hji
    omega
  · contradiction
 | right j=>
  simp only[sylvester,Matrix.of_apply,dWr,Fin.addCases_right,Fin.val_natAdd] at *
  split at hn
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    rw[if_pos h,Nat.add_mul]
    have hd:=hR _ hn
    rw[Nat.sub_mul] at hd
    have hm:=Nat.mul_le_mul_right k hji
    omega
  · contradiction
theorem dWA{k x H:ℕ}
  (hR:atw R k (e*k+H))(hP:atw P k (q*k+x)):
  (resultant R P e q).natDegree≤e*(q*k+x)+q*H:=by
 rw[resultant,Matrix.det_apply]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 apply(natDegree_smul_le _ _).trans
 by_cases hv:∃i,sylvester R P e q (σ i) i=0
 · obtain⟨i,hi⟩:=hv
   rw[Finset.prod_eq_zero (f:=fun j=>sylvester R P e q (σ j) j) (Finset.mem_univ i) hi,natDegree_zero]
   omega
 push Not at hv
 apply(natDegree_prod_le _ _).trans
 have h:=Finset.sum_le_sum (s:=Finset.univ)
  (fun i _=>dWF hR hP (σ i) i (hv i))
 rw[Finset.sum_add_distrib,dWs,Equiv.sum_comp σ (fun i=>i.val*k)] at h
 omega
theorem dW1
  (hd:(C X)^d∣P.comp (C X*X)):agv P d:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff] at hd
 intro j
 rw[X_pow_dvd_iff]
 intro i hi
 have hc:=hd j
 rw[comp_C_mul_X_coeff] at hc
 have ha:=X_pow_dvd_iff.mp hc (i+j) (by omega)
 rwa[coeff_mul_X_pow] at ha
theorem dWW(hr:r≤e)(hR:agv R r)
  {Q:K[X][X]}(hQ:(C X)^d∣Q.comp (C X*X))
  (hs:(C X)^d∣P.comp (C X*X)+X*Q.comp (C X*X)):
  (X:K[X])^(r*d)∣resultant R P e q:=by
 have hp:(C X)^d∣P.comp (C X*X):=by
  have hx:=dvd_sub hs (dvd_mul_of_dvd_right hQ X)
  simpa using hx
 exact dWX hr hR (dW1 hp)
theorem aNl(hq:P.natDegree≤q)(a:K[X]):
  resultant (R.taylor a) (P.taylor a) R.natDegree q =
   resultant R P R.natDegree q:=by
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le hq
 rw[resultant_add_right_deg _ _ _ _ _ (by simp:(P.taylor a).natDegree≤P.natDegree),
  resultant_add_right_deg R P _ _ _ le_rfl,coeff_taylor_natDegree]
 have ht:=resultant_taylor R P a
 rw[natDegree_taylor,natDegree_taylor] at ht
 rw[ht,leadingCoeff]
end
section
open Polynomial
open scoped Polynomial
section
variable{K:Type*} [Field K]{R S:K[X][X]}{c d r s e:ℕ}
section
def dXi(F:K[X][X]):K[X][X]:=F.comp (C X*X)
def fiber(F:K[X][X]):K[X]:=F.map (evalRingHom 0)
theorem dWM:fiber (R*S)=fiber R*fiber S:=Polynomial.map_mul _
theorem dXj:dXi (R*S)=dXi R*dXi S:=mul_comp _ _ _
theorem c2W(i:ℕ):(fiber R).coeff i=(R.coeff i).coeff 0:=by
 simp[fiber,coeff_map,coeff_zero_eq_eval_zero]
theorem dWZ:agv R r↔(C X)^r∣dXi R:=by
 refine⟨?_,dW1⟩
 intro h
 rw[dXi,←map_pow,C_dvd_iff_dvd_coeff]
 intro i
 rw[comp_C_mul_X_coeff]
 have hh:=mul_dvd_mul (h i) (dvd_refl (X^i))
 rw[←pow_add] at hh
 exact dvd_trans (pow_dvd_pow X (by omega)) hh
theorem dW3(R:K[X][X]):agv R 0:=
 fun j=>by simp
theorem dW0(a:agv R r)(b:agv S s):agv (R*S) (r+s):=by
 rw[dWZ,dXj,pow_add]
 exact mul_dvd_mul (dWZ.mp a) (dWZ.mp b)
theorem dWY(a:agv R r):X^r∣fiber R:=by
 rw[X_pow_dvd_iff]
 intro i hi
 rw[c2W]
 exact X_pow_dvd_iff.mp (a i) 0 (by omega)
structure dWq(R:K[X][X]) (r:ℕ):Prop where
 low:agv R r
 top:(R.coeff r).coeff 0≠0
theorem dWq.mul(a:dWq R r)(b:dWq S s):dWq (R*S) (r+s):=by
 refine⟨dW0 a.low b.low,?_⟩
 rw[←c2W,dWM]
 obtain⟨U,hu⟩:=dWY a.low
 obtain⟨V,hv⟩:=dWY b.low
 have A:=a.top
 have B:=b.top
 rw[←c2W,hu,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at A
 rw[←c2W,hv,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at B
 rw[hu,hv,mul_mul_mul_comm,←pow_add,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero]
 exact mul_ne_zero A B
theorem dWq.pow(a:dWq R r)(e:ℕ):dWq (R^e) (e*r):=by
 induction e with
 | zero=>rw[pow_zero,zero_mul];exact⟨dW3 _,by simp⟩
 | succ e hi=>rw[pow_succ,Nat.succ_mul];exact hi.mul a
theorem dW9(hf:fiber R≠0)(he:R.natDegree≤1):∃r,dWq R r:=by
 by_cases hc:(R.coeff 0).coeff 0=0
 · refine⟨1,?_,?_⟩
   · intro i
     rcases Nat.eq_zero_or_pos i with hi|hi
     · subst i;simpa[X_dvd_iff] using hc
     · simp[show 1-i=0 by omega]
   · intro h
     apply hf
     ext i
     rw[c2W,coeff_zero]
     by_cases hi:i≤1
     · interval_cases i<;>assumption
     · rw[coeff_eq_zero_of_natDegree_lt (by omega:R.natDegree< i),coeff_zero]
 exact⟨0,dW3 _,hc⟩
theorem dWq.bound(h:dWq R r):r≤R.natDegree:=by
 by_contra! hlt
 exact h.top (by rw[coeff_eq_zero_of_natDegree_lt hlt,coeff_zero])
end
section
structure ExactAt(R:K[X][X]) (r:ℕ):Prop where
 low:agv R r
 high:¬agv R (r+1)
theorem dWq.exactAt(h:dWq R r):ExactAt R r:=by
 refine⟨h.low,?_⟩
 intro ho
 exact h.top (X_pow_dvd_iff.mp (ho r) 0 (by omega))
lemma dWH{G:Type*} [CommRing G][IsDomain G]{p a b:G}
  (hp:Prime p)(ha:p^r∣a)(hb:p^s∣b)
  (ha':¬p^(r+1)∣a)(hb':¬p^(s+1)∣b):
  ¬p^(r+s+1)∣a*b:=by
 obtain⟨u,rfl⟩:=ha
 obtain⟨v,rfl⟩:=hb
 rw[pow_succ] at ha' hb'
 rw[pow_succ,pow_add,mul_mul_mul_comm (p^r) u (p^s)]
 have hu:=pow_ne_zero r hp.ne_zero
 have hv:=pow_ne_zero s hp.ne_zero
 rw[mul_dvd_mul_iff_left hu] at ha'
 rw[mul_dvd_mul_iff_left hv] at hb'
 rw[mul_dvd_mul_iff_left (mul_ne_zero hu hv)]
 exact fun h=>(hp.dvd_or_dvd h).elim ha' hb'
theorem ExactAt.mul(a:ExactAt R r)(b:ExactAt S s):ExactAt (R*S) (r+s):=by
 refine⟨dW0 a.low b.low,?_⟩
 rw[dWZ,dXj]
 exact dWH (prime_C_iff.mpr prime_X) (dWZ.mp a.low) (dWZ.mp b.low)
  (mt dWZ.mpr a.high) (mt dWZ.mpr b.high)
theorem ExactAt.pow(a:ExactAt R r)(e:ℕ):ExactAt (R^e) (e*r):=by
 induction e with
 | zero=>
  have h:dWq (1:K[X][X]) 0:=⟨dW3 _,by simp⟩
  simpa using h.exactAt
 | succ e hi=>rw[pow_succ,Nat.succ_mul];exact hi.mul a
theorem ExactAt.cast{u:K[X]}(hu:X^c∣u)(hu':¬X^(c+1)∣u):
  ExactAt (C u) c:=by
 constructor
 · intro i
   by_cases hi:i=0
   · simpa[hi] using hu
   simp[coeff_C,hi]
 · intro h
   exact hu' (by simpa using h 0)
theorem dWI(hf:fiber R≠0)(he:R.natDegree≤2):
  ∃r≤2,ExactAt R r∧(dWq R r∨(r=1∧(R.coeff 1).coeff 0=0)):=by
 by_cases h₀:(R.coeff 0).coeff 0=0
 · have h₁:agv R 1:=by
    intro i
    rcases Nat.eq_zero_or_pos i with hi|hi
    · subst i;simpa[X_dvd_iff] using h₀
    simp[show 1-i=0 by omega]
   by_cases h₂:agv R 2
   · have h:dWq R 2:=by
      refine⟨h₂,?_⟩
      intro bad
      apply hf
      ext i
      rw[c2W,coeff_zero]
      rcases lt_trichotomy i 2 with hi|hi|hi
      · exact X_pow_dvd_iff.mp (h₂ i) 0 (by omega)
      · rwa[hi]
      rw[coeff_eq_zero_of_natDegree_lt (by omega:R.natDegree< i),coeff_zero]
     exact⟨2,le_rfl,h.exactAt,.inl h⟩
   refine⟨1,by decide,⟨h₁,h₂⟩,?_⟩
   by_cases h:(R.coeff 1).coeff 0=0
   · exact .inr ⟨rfl,h⟩
   exact .inl ⟨h₁,h⟩
 have h:dWq R 0:=⟨dW3 _,h₀⟩
 exact⟨0,Nat.zero_le _,h.exactAt,.inl h⟩
lemma dWJ(h:ExactAt R r):
  ∃i j,i+j=r∧(R.coeff i).coeff j≠0:=by
 have he:¬∀i:ℕ,(X:K[X])^(r+1-i)∣R.coeff i:=h.high
 simp only[X_pow_dvd_iff] at he
 push Not at he
 obtain⟨i,j,hj,hij⟩:=he
 have:¬ j<r-i:=fun ht=>hij (X_pow_dvd_iff.mp (h.low i) j ht)
 exact⟨i,j,by omega,hij⟩
end
end
section
variable{K:Type} [Field K]
variable{R P Q:K[X][X]}{u:K[X]}{c r s e n q:ℕ}
theorem dWV
  (hr:r≤e)(hR:agv R r)(hdeg:R.natDegree≤e)
  (hn:0<n)(he:n*e+1≤q)(hu:X∣u)
  (hs:(C X)^s∣P.comp (C X*X)+X*(C u*R^n).comp (C X*X)):
  (X:K[X])^(r*s)∣resultant R P e q:=by
 obtain⟨v,rfl⟩:=hu
 obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
 have hd:(C v*X*R^m).natDegree+e≤q:=by
  have h0:=natDegree_mul_le (p:=C v) (q:=X)
  have h1:=natDegree_mul_le (p:=C v*X) (q:=R^m)
  rw[natDegree_C,natDegree_X] at h0
  rw[natDegree_pow] at h1
  rw[Nat.succ_mul] at he
  have:=Nat.mul_le_mul_left m hdeg
  omega
 have hp:agv (P+R*(C v*X*R^m)) s:=by
  apply dW1
  rw[add_comp,mul_comp,mul_comp,mul_comp,C_comp,X_comp,pow_comp]
  rw[mul_comp,C_comp,pow_succ,mul_comp,pow_comp,map_mul] at hs
  convert hs using 1
  ring
 rw[←resultant_add_mul_right R P (C v*X*R^m) e q hd hdeg]
 exact dWX hr hR hp
def exception(c n r s:ℕ):=if c=0∧n*r<s then 1 else 0
theorem dWG(hu:X^c∣u)(hu':¬ X^(c+1)∣u)
  (hR:ExactAt R r)(hr:r≤e)(hdeg:R.natDegree≤e)
  (hn:0<n)(he:n*e+1≤q)
  (h0:Polar.t K^s∣Polar.sample 1 P (C u*R^n) 0)
  (h1:Polar.t K^s∣Polar.sample 1 P (C u*R^n) 1):
  let v:=exception c n r s
  s≤n*r+c+(if c+v=0 then 0 else 1) ∧
   (v=0∨(v=1∧c=0∧ ¬dWq R r)) ∧
   (X:K[X])^(r*(s-v))∣resultant R P e q:=by
 intro v
 have hQ:=(ExactAt.cast hu hu').mul (hR.pow n)
 obtain⟨i,j,hij,hw⟩:=dWJ hQ
 have hb:=Polar.awu h0 h1 hw
 have hz:=Polar.dW6 h0
 by_cases hc:c=0
 · subst c
   by_cases hs:n*r<s
   · have hv:v=1:=if_pos ⟨rfl,hs⟩
     refine⟨by rw[hv];norm_num;omega,.inr ⟨hv,rfl,?_⟩,?_⟩
     · intro hsharp
       have hu0:dWq (C u) 0:=by
        refine⟨dW3 _,?_⟩
        simpa[X_dvd_iff] using hu'
       have hx:=Polar.awu h0 h1 (hu0.mul (hsharp.pow n)).top
       omega
     exact dWW hr hR.low
      (dvd_trans (pow_dvd_pow _ (by omega)) (dWZ.mp hQ.low))
      (dvd_trans (pow_dvd_pow _ (by omega)) hz)
   have hv:v=0:=if_neg (fun h=>hs h.2)
   refine⟨by omega,.inl hv,?_⟩
   exact dWW hr hR.low
    (dvd_trans (pow_dvd_pow _ (by omega)) (dWZ.mp hQ.low))
    (dvd_trans (pow_dvd_pow _ (by omega)) hz)
 have hv:v=0:=if_neg (fun h=>hc h.1)
 refine⟨by split<;>omega,.inl hv,?_⟩
 rw[hv,Nat.sub_zero]
 exact dWV hr hR.low hdeg hn he
  (dvd_trans (dvd_pow_self _ hc) hu) hz
end
end
section
open Polynomial Finset
open scoped Polynomial
variable{K:Type} [Field K]{P R:K[X][X]}{k x c e q:ℕ}
def aCr(a b:K):K[X][X] →+* K[X][X]:=
 (taylorAlgHom (C b)).toRingHom.comp (Polynomial.mapRingHom (taylorAlgHom a).toRingHom)
theorem dWQ(a b:K)(T:K[X][X]):
  aCr a b T=taylor (C b) (T.map (taylorAlgHom a).toRingHom):=rfl
theorem dWS(a b:K)(T:K[X][X]):(aCr a b T).natDegree=T.natDegree:=by
 rw[dWQ,natDegree_taylor,natDegree_map_eq_of_injective]
 exact taylor_injective a
theorem dWP(a b:K)(u:K[X]):aCr a b (C u)=C (taylor a u):=by
 rw[dWQ,map_C,taylor_C];rfl
theorem dWR(a b:K)(h:R.IsPrimitive):fiber (aCr a b R)≠0:=by
 intro hx
 rw[fiber,dWQ,map_taylor,taylor_eq_zero] at hx
 have hn:C (X-C a)∣R:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  have ht:=congrArg (fun B:K[X]=>B.coeff i) hx
  simp only[coeff_map,coeff_zero] at ht
  rw[dvd_iff_isRoot,IsRoot.def,←taylor_coeff_zero,coeff_zero_eq_eval_zero]
  exact ht
 exact(prime_X_sub_C a).not_unit ((isPrimitive_iff_isUnit_of_C_dvd.mp h) _ hn)
theorem dWT(a b:K)(hp:P.natDegree≤q):
  resultant (aCr a b R) (aCr a b P) R.natDegree q =
   taylor a (resultant R P R.natDegree q):=by
 have he:(R.map (taylorAlgHom a).toRingHom).natDegree=R.natDegree:=by
  simpa only[dWQ,natDegree_taylor] using dWS a b R
 have hq:(P.map (taylorAlgHom a).toRingHom).natDegree≤q:=natDegree_map_le.trans hp
 rw[dWQ,dWQ,←he,aNl hq,he,resultant_map_map]
 rfl
theorem dWO(a b:K)(hf:fiber (aCr a b R)≠0)
  (hl:∀T,Prime T→T∣R→T.natDegree≤1):∃r,dWq (aCr a b R) r:=by
 revert hf hl
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp[fiber]
 | h₂ x hx=>
  intro hf _
  exact dW9 hf (by rw[dWS,natDegree_eq_zero_of_isUnit hx];omega)
 | h₃ z p _ hp ih=>
  intro hf hl
  rw[map_mul,dWM] at hf
  obtain⟨r,hr⟩:=dW9 (left_ne_zero_of_mul hf)
   (by rw[dWS];exact hl p hp (dvd_mul_right p z))
  obtain⟨s,hs⟩:=ih (right_ne_zero_of_mul hf) (fun T ht hd=>
   hl T ht (dvd_mul_of_dvd_right hd p))
  rw[map_mul]
  exact⟨_,hr.mul hs⟩
theorem dXh(u:K[X])(a:K)(m:ℕ):
  X^m∣taylor a u↔(X-C a)^m∣u:=by
 constructor
 · rintro ⟨v,hv⟩
   refine⟨taylor (-a) v,taylor_injective a ?_⟩
   rw[hv,taylor_mul,taylor_pow,taylor_X_sub_C,taylor_taylor,add_neg_cancel,taylor_zero]
 rintro ⟨v,rfl⟩
 rw[taylor_mul,taylor_pow,taylor_X_sub_C]
 exact dvd_mul_right _ _
theorem dXg{u:K[X]}(hu:u≠0)(a:K):
  X^(rootMultiplicity a u)∣taylor a u∧ ¬ X^(rootMultiplicity a u +1)∣taylor a u:=by
 rw[dXh,dXh]
 exact⟨pow_rootMultiplicity_dvd u a,pow_rootMultiplicity_not_dvd hu a⟩
theorem dXc{ι:Type} [Fintype ι]{a:ι→K}(ha:Function.Injective a)
  (u:K[X]): ∑i,rootMultiplicity (a i) u≤u.natDegree:=by
 classical
 let B:=univ.image a ∪ u.roots.toFinset
 have hb: ∑z∈u.roots.toFinset,u.roots.count z= ∑z∈B,u.roots.count z:=by
  apply sum_subset (subset_union_right)
  intro z _ hz
  exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
 have h:=(Multiset.toFinset_sum_count_eq u.roots).trans_le (card_roots' u)
 rw[hb] at h
 refine le_trans ?_ h
 have ht:(∑i,rootMultiplicity (a i) u)= ∑z∈univ.image a,u.roots.count z:=by
  rw[sum_image ha.injOn]
  simp only[count_roots]
 rw[ht]
 exact sum_le_sum_of_subset subset_union_left
end
end a6D.adI.Syl
end
noncomputable section
namespace a6D.adI.Syl
open Polynomial
variable{K:Type*} [Field K]{R:K[X][X]}{u:K[X]}{n e k x:ℕ}
theorem dXf(hu:u≠0)(hR:R≠0)(hdeg:R.natDegree=e)
  (hn:n=1∨(n=2∧e=2))(he:n*e≤4)
  (hQ:atw (C u*R^n) k (4*k+x)):
  ∃H:ℕ,atw R k (e*k+H)∧u.natDegree+n*H≤(4-n*e)*k+x:=by
 have hp (j:ℕ) (hj:(R^n).coeff j≠0):
   u.natDegree+((R^n).coeff j).natDegree+j*k≤4*k+x:=by
  have hh:=hQ j (by rw[coeff_C_mul];exact mul_ne_zero hu hj)
  rw[coeff_C_mul,natDegree_mul hu hj] at hh
  exact hh
 have ht:R.coeff e≠0:=by
  rw[←hdeg]
  exact leadingCoeff_ne_zero.mpr hR
 rcases hn with rfl | ⟨rfl,rfl⟩
 · simp only[one_mul,pow_one] at he hp ⊢
   have hl:=hp e ht
   have hd:=Nat.mul_le_mul_right k he
   refine⟨(4-e)*k+x-u.natDegree,?_,?_⟩
   · intro j hj
     have:=hp j hj
     rw[Nat.sub_mul]
     omega
   · rw[Nat.sub_mul]
     omega
 have htop:(R^2).coeff 4=R.coeff 2^2:=by
  have h:=leadingCoeff_pow R 2
  unfold leadingCoeff at h
  rw[natDegree_pow,hdeg] at h
  exact h
 have h4:=hp 4 (by rw[htop];exact pow_ne_zero 2 ht)
 rw[htop,natDegree_pow] at h4
 have h0:u.natDegree+2*(R.coeff 0).natDegree≤4*k+x:=by
  by_cases hz:R.coeff 0=0
  · rw[hz,natDegree_zero]
    omega
  have hbot:(R^2).coeff 0=R.coeff 0^2:=by simp[pow_two]
  have hh:=hp 0 (by rw[hbot];exact pow_ne_zero 2 hz)
  rw[hbot,natDegree_pow] at hh
  omega
 have h2:u.natDegree+((R^2).coeff 2).natDegree+2*k≤4*k+x:=by
  by_cases hz:(R^2).coeff 2=0
  · rw[hz,natDegree_zero]
    omega
  exact hp 2 hz
 have mid:R.coeff 1^2 =
   (R^2).coeff 2-(R.coeff 0*R.coeff 2+R.coeff 2*R.coeff 0):=by
  rw[pow_two R,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num[Finset.sum_range_succ]
 <;>ring
 have hm:=natDegree_sub_le ((R^2).coeff 2)
  (R.coeff 0*R.coeff 2+R.coeff 2*R.coeff 0)
 rw[←mid,natDegree_pow] at hm
 have ha:=natDegree_add_le (R.coeff 0*R.coeff 2) (R.coeff 2*R.coeff 0)
 have hb:=natDegree_mul_le (p:=R.coeff 0) (q:=R.coeff 2)
 have hc:=natDegree_mul_le (p:=R.coeff 2) (q:=R.coeff 0)
 have h1:u.natDegree+2*(R.coeff 1).natDegree+2*k≤4*k+x:=by omega
 clear hm ha hb hc
 refine⟨(x-u.natDegree)/2,?_,by omega⟩
 intro j hj
 have hj':=le_of_not_gt (fun hh=>hj (coeff_eq_zero_of_natDegree_lt hh))
 have hcases:j=0∨j=1∨j=2:=by omega
 rcases hcases with rfl | rfl | rfl<;>omega
end a6D.adI.Syl
end
namespace a6D.adI
open Finset
section
def dXe(q e:ℕ):ℕ:=
 match q,e with
 | 5,0=>262144
 | 5,1=>262144
 | 5,2=>54000
 | 5,3=>23900
 | 5,4=>18000
 | 6,0=>262144
 | 6,1=>262144
 | 6,2=>262144
 | 6,3=>45200
 | 6,4=>30000
 | 6,5=>37100
 | _,_=>0
theorem dWw{ι:Type*}(J:Finset ι)
  (s r c v w:ι→ℕ)(e K x E H:ℕ)
  (hj:J.card=262144)(he:e≤4)
  (hk:132039≤K)(hk':K≤132407)(hE:E≤2672)
  (hR:∀i∈J,r i≤e)
  (hV:∀i∈J,v i=0∨(v i=1∧0<r i∧r i<e))
  (hs:∀i∈J,s i≤6)
  (hs':∀i∈J,s i≤r i+c i+if c i+v i=0 then 0 else 1)
  (hw:∀i∈J,s i*r i≤w i+v i*r i)
  (hC:(∑i∈J,c i)+H≤(4-e)*K+x)
  (hW:(∑i∈J,w i)≤e*(5*K+x)+5*H)
  (hL:(∑i∈J,v i)≤dXe 5 e):
  50*(∑i∈J,s i)+71*E≤50*(2*262144+3*K+800)+71*x:=by
 interval_cases e
 · have loc (i:ι) (hi:i∈J):
     1*s i≤1+1*c i+0*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     5*s i≤7+5*c i+1*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     5*s i≤7+5*c i+1*w i+2*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤54000 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     70*s i≤131+69*c i+10*w i+39*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤23900 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     50*s i≤102+43*c i+7*w i+35*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤18000 at hL
   norm_num at hC hW hsum
   omega
theorem dWx{ι:Type*}(J:Finset ι)
  (s r c v w:ι→ℕ)(e K x E H:ℕ)
  (hj:J.card=262144)(he:e≤5)
  (hk:132039≤K)(hk':K≤132282)(hE:E≤2422)
  (hR:∀i∈J,r i≤e)
  (hV:∀i∈J,v i=0∨(v i=1∧0<r i∧r i<e))
  (hs:∀i∈J,s i≤7)
  (hs':∀i∈J,s i≤r i+c i+if c i+v i=0 then 0 else 1)
  (hw:∀i∈J,s i*r i≤w i+v i*r i)
  (hC:(∑i∈J,c i)+H≤(5-e)*K+x)
  (hW:(∑i∈J,w i)≤e*(6*K+x)+6*H)
  (hL:(∑i∈J,v i)≤dXe 6 e):
  20*(∑i∈J,s i)+29*E≤20*(3*262144+327700)+29*x:=by
 interval_cases e
 · have loc (i:ι) (hi:i∈J):
     1*s i≤1+1*c i+0*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     1*s i≤2+1*c i+0*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     71*s i≤144+60*c i+10*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     7*s i≤14+6*c i+1*w i+3*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤45200 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     49*s i≤97+43*c i+7*w i+36*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤30000 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     9*s i≤22+8*c i+1*w i+7*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤37100 at hL
   norm_num at hC hW hsum
   omega
end
section
theorem dWy{ι:Type*}(J:Finset ι)
  (s r c v w z:ι→ℕ)(n K x E H:ℕ)
  (hj:J.card=262144)(hn:1≤n)(hn':n≤2)
  (hk:132039≤K)(hk':K≤132407)(hE:E≤2672)
  (hR:∀i∈J,r i≤2)
  (hV:∀i∈J,v i=0∨(v i=1∧r i=1∧c i=0))
  (hs:∀i∈J,s i≤6)
  (hs':∀i∈J,s i≤n*r i+c i+if c i+v i=0 then 0 else 1)
  (hw:∀i∈J,s i*r i≤w i+v i*r i)
  (hz:∀i∈J,r i*(r i-1)+v i≤z i)
  (hC:(∑i∈J,c i)+n*H≤(4-2*n)*K+x)
  (hW:(∑i∈J,w i)≤2*(5*K+x)+5*H)
  (hZ:(∑i∈J,z i)≤2*K+2*H):
  50*(∑i∈J,s i)+71*E≤50*(2*262144+3*K+800)+71*x:=by
 interval_cases n
 · have loc (i:ι) (hi:i∈J):
     9*s i≤15+9*c i+1*w i+2*z i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    have hz0:=hz i hi
    generalize hr:r i=u at hc hv hs1 hw0 hz0
    interval_cases u<;>split at hs1<;>norm_num at hw0 hz0 hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     13*s i≤30+14*c i+2*w i+5*z i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    have hz0:=hz i hi
    generalize hr:r i=u at hc hv hs1 hw0 hz0
    interval_cases u<;>split at hs1<;>norm_num at hw0 hz0 hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   norm_num at hC hW hsum
   omega
end
end a6D.adI
noncomputable section
namespace a6D.adI.Syl
open Polynomial Finset
open scoped Polynomial Classical
variable{K I:Type} [Field K][Fintype I]{P Q R:K[X][X]}
variable{u:K[X]}{a b:I→K}{k x E n e:ℕ}{s:I→ℕ}
def dXa(P Q:K[X][X])(a b:I→K)(s:I→ℕ):=
 ∀i:I, ∀v,Polar.t K^s i∣Polar.sample 1
   (aCr (a i) (b i) P) (aCr (a i) (b i) Q) v
theorem abZ(hp:P.natDegree≤5)
  (hR:R≠0)(hdeg:R.natDegree=e)
  (hn:0<n)(he:n*e≤4)
  (hu:u≠0)(heq:Q=C u*R^n)(hrel:IsRelPrime P Q)
  (hrow:dXa P Q a b s)(i:I)
  {r:ℕ}(hr:r≤e)(hord:ExactAt (aCr (a i) (b i) R) r):
  let c:=rootMultiplicity (a i) u
  let v:=exception c n r (s i)
  let w:=rootMultiplicity (a i) (resultant R P e 5)
  s i≤n*r+c+(if c+v=0 then 0 else 1) ∧
  (v=0∨(v=1∧c=0∧ ¬dWq (aCr (a i) (b i) R) r)) ∧
  s i*r≤w+v*r:=by
 subst e
 intro c v w
 have hd:R∣Q:=by rw[heq];exact dvd_mul_of_dvd_right (dvd_pow_self R hn.ne') _
 have hne:=dW7 hR (hrel.symm.of_dvd_left hd) hp
 have hs:=hrow i
 rw[heq,map_mul,map_pow,dWP] at hs
 obtain⟨hu₁,hu₂⟩:=dXg hu (a i)
 have deg:(aCr (a i) (b i) R).natDegree≤R.natDegree:=(dWS ..).le
 obtain⟨hlim,hcase,hdiv⟩:=dWG hu₁ hu₂ hord hr deg hn
   (by omega:n*R.natDegree+1≤5) (hs 0) (hs 1)
 refine⟨hlim,hcase,?_⟩
 rw[dWT _ _ hp,dXh] at hdiv
 have hw:r*(s i-v)≤w:=(le_rootMultiplicity_iff hne).mpr hdiv
 rw[mul_comm,Nat.sub_mul] at hw
 exact Nat.sub_le_iff_le_add.mp hw
theorem dXb(hI:Fintype.card I=262144)(ha:Function.Injective a)
  (hk:132039≤k)(hk':k≤132407)(hE:E≤2672)
  (hp:P.natDegree≤5)(wp:atw P k (5*k+x))
  (hq:Q.natDegree≤4)(wq:atw Q k (4*k+x))
  (hQ:Q≠0)(hrel:IsRelPrime P Q)
  (hs:∀i,s i≤6)(hrow:dXa P Q a b s)
  (hlin:∀T,Prime T→T∣Q→T.natDegree≤1):
  50*(∑i,s i)+71*E≤50*(2*262144+3*k+800)+71*x:=by
 let R:=Q.primPart
 let u:=Q.content
 let e:=R.natDegree
 have hR:R≠0:=primPart_ne_zero Q
 have heq:Q=C u*R^1:=by rw[pow_one];exact eq_C_content_mul_primPart Q
 have hu:u≠0:=by intro h;rw[h,map_zero,zero_mul] at heq;exact hQ heq
 have hd:R∣Q:=primPart_dvd Q
 have he:e≤4:=(natDegree_le_of_dvd hd hQ).trans hq
 have h1e:1*e≤4:=by omega
 obtain⟨H,hwR,hH⟩:=dXf hu hR (show R.natDegree=e by rfl)
  (.inl rfl) h1e (show atw (C u*R^1) k (4*k+x) by rw[←heq];exact wq)
 simp only[one_mul] at hH
 have hlocal (i:I):∃r:ℕ,dWq (aCr (a i) (b i) R) r:=
  dWO _ _ (dWR _ _ (isPrimitive_primPart Q))
   (fun T hT hi=>hlin T hT (hi.trans hd))
 choose r hr using hlocal
 let c (i:I):=rootMultiplicity (a i) u
 let w (i:I):=rootMultiplicity (a i) (resultant R P e 5)
 have br (i:I):r i≤e:=by
  have hh:=(hr i).bound
  rw[dWS] at hh
  exact hh
 have eqs (i:I):s i≤r i+c i+(if c i+0=0 then 0 else 1) ∧
   s i*r i≤w i+0*r i:=by
  have h:=abZ hp hR (show R.natDegree=e by rfl) (by decide:0<1) h1e hu heq
   hrel hrow i (br i) (hr i).exactAt
  have hv:exception (c i) 1 (r i) (s i)=0:=
   h.2.1.resolve_right (fun hn=>hn.2.2 (hr i))
  exact⟨by simpa only[hv,one_mul] using (show
    s i≤1*r i+c i+(if c i+exception (c i) 1 (r i) (s i)=0 then 0 else 1)
    from h.1),by rw[←hv];exact h.2.2⟩
 refine dWw univ s r c (fun _=>0) w e k x E H
  (by simpa using hI) he hk hk' hE (fun i _=>br i)
  (fun _ _=> .inl rfl) (fun i _=>hs i) (fun i _=>(eqs i).1)
  (fun i _=>(eqs i).2) ?_ ?_ (by simp)
 · exact le_trans (Nat.add_le_add_right (dXc ha u) H) hH
 exact le_trans (dXc ha _) (dWA hwR wp)
theorem dXd(hI:Fintype.card I=262144)(ha:Function.Injective a)
  (hk:132039≤k)(hk':k≤132407)(hE:E≤2672)
  (hp:P.natDegree≤5)(wp:atw P k (5*k+x))
  (wq:atw Q k (4*k+x))(hQ:Q≠0)(hrel:IsRelPrime P Q)
  (hs:∀i,s i≤6)(hrow:dXa P Q a b s)
  (ht:(2:K)≠0)(heq:Q=C u*R^n)
  (hR:Prime R)(hr₂:R.natDegree=2)(hn:n=1∨n=2):
  50*(∑i,s i)+71*E≤50*(2*262144+3*k+800)+71*x:=by
 have hu:u≠0:=by intro h;rw[h,map_zero,zero_mul] at heq;exact hQ heq
 have he:n*2≤4:=by omega
 obtain⟨H,hwR,hH⟩:=dXf hu hR.ne_zero hr₂
  (by omega:n=1∨(n=2∧2=2)) he (show atw (C u*R^n) k (4*k+x) by rw[←heq];exact wq)
 rw[mul_comm n 2] at hH
 have hprim:=hR.irreducible.isPrimitive (by omega)
 have hlocal (i:I):=dWI (dWR (a i) (b i) hprim)
  (by rw[dWS,hr₂])
 choose r br hh hcase using hlocal
 let c (i:I):=rootMultiplicity (a i) u
 let v (i:I):=exception (c i) n (r i) (s i)
 let w (i:I):=rootMultiplicity (a i) (resultant R P 2 5)
 let z (i:I):=rootMultiplicity (a i) (Quadratic.ddW R)
 have hmain (i:I):=abZ hp hR.ne_zero hr₂ (by omega:0<n) he hu heq
  hrel hrow i (br i) (hh i)
 have hv (i:I):v i=0∨(v i=1∧r i=1∧c i=0 ∧
   ((aCr (a i) (b i) R).coeff 1).coeff 0=0):=by
  rcases (hmain i).2.1 with h|⟨h,h₀,ha⟩
  · exact .inl h
  have hb:=(hcase i).resolve_left ha
  exact .inr ⟨h,hb.1,h₀,hb.2⟩
 have hd (i:I):r i*(r i-1)+v i≤z i:=by
  have hv':=hv i
  have hdiv:=Quadratic.dWB (br i) (by omega:v i≤1)
   (R:=aCr (a i) (b i) R) (fun ht=>by
    rcases hv' with h|⟨_,h,_,hs⟩
    · omega
    exact⟨h,hs⟩) (hh i).low
  have hdeg:(R.map (taylorAlgHom (a i)).toRingHom).natDegree≤2:=
   natDegree_map_le.trans hr₂.le
  rw[dWQ,Quadratic.dWE hdeg,Quadratic.dWC,dXh] at hdiv
  exact(le_rootMultiplicity_iff (Quadratic.dWD ht hR hr₂)).mpr hdiv
 refine dWy univ s r c v w z n k x E H
  (by simpa using hI) (by omega) (by omega) hk hk' hE (fun i _=>br i)
  (fun i _=>by have:=hv i;omega) (fun i _=>hs i)
  (fun i _=>(hmain i).1) (fun i _=>(hmain i).2.2) (fun i _=>hd i) ?_ ?_ ?_
 · exact le_trans (Nat.add_le_add_right (dXc ha u) _) hH
 · exact le_trans (dXc ha _) (dWA hwR wp)
 exact le_trans (dXc ha _) (Quadratic.ae2 hwR)
end a6D.adI.Syl
end
noncomputable section
namespace a6D.adI
open Polynomial Finset
open scoped Polynomial Classical
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable[Infinite K][NeZero (2:K)]{F:dTU K}{h x:ℕ}
theorem Sites.dW4(z:Sites K I J R h)(hl:968≤h)(hu:h≤1336)
  (hF:Prime F)(hz:MvPolynomial.degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (hx:altitude (131071+h) F=5*(131071+h)-1+x)
  (hc:Rational.dVK (Rational.bi K (axa 1 F))):
  ∀s:I→ℕ,z.dWt F 6 s →
   50*(∑i,s i)+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x:=by
 intro s hs
 obtain⟨hQ,hrel⟩:=Rational.relation hF hz
 obtain⟨hp,wp,hd,wq⟩:=Rational.dW5 (by omega:0<131071+h) hq hx
 let a:=fun i=>Rational.dWN K (z.x i)
 let b:=fun i=>Rational.dWN K (z.r i)
 have ha:Function.Injective a:=by
  intro i j hij
  have h:=(Rational.dWN K).injective hij
  have he:Sum.inl (β:=J ⊕ R) i=Sum.inl j:=z.separate h
  exact Sum.inl.inj he
 have hrow:Syl.dXa (Rational.bi K (axa 0 F)) (Rational.bi K (axa 1 F)) a b s:=
  fun i v=>hs.rows hz i v
 have hs₀:∀i,s i≤6:=hs.upper hz hF hq
 have hk:132039≤131071+h:=by omega
 have hk':131071+h≤132407:=by omega
 have hE:z.dWK F≤2672:=(z.dWL F).trans (by omega)
 rcases hc with hc|⟨u,A,n,heq,hA,hd,hn⟩
 · have:=Syl.dXb z.size ha hk hk' hE hp wp hd wq hQ hrel hs₀ hrow hc
   omega
 have ht:(2:Rational.Param K)≠0:=by
  intro ht
  apply NeZero.ne (2:K)
  apply(Rational.dWN K).injective
  simpa only[map_ofNat,map_zero] using ht
 have:=Syl.dXd z.size ha hk hk' hE hp wp wq hQ hrel hs₀ hrow ht heq hA hd hn
 omega
end a6D.adI
end
