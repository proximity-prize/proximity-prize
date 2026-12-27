import ProximityPrize.SubmissionBinaryLower.FlexFanPoint68
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable [pricing : Pricing72]
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
/-- The same projected mass has total contact at most four at the
    marked point and marked unit mass at most five sixths.  At order
    one of the denominator the degree of B bounds the unmarked mass. -/
theorem thinOne67 [Infinite L] [Fintype I] [Nonempty I]
 (r:Repair h B e P Q a p 4 (2*1) 0 0) (he:e=14) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p 1≤3*unitPrice72 e:=by
 subst e
 let M:=capW a p 1 1
 have cap (i:I):3*a i+2*1+0*p i≤M i:=by unfold M capW capV;omega
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have data:Inputs h B 4 14 P Q a (fun i=>a i+2) M:=by
  have eq:demand a p (2*1) 0=(fun i=>a i+2):=by
   funext i
   simp [demand]
  simpa only [eq,pow_zero,map_one,one_mul,mul_one] using r.inputs cap
 have cov:lowCover60 p (5/6) (kernel P Q M):=by
  intro η
  have h0:=cover54 r.trial r.pq pm fan (.inr (.inl rfl)) η
  norm_num at h0 ⊢
  exact h0
 obtain ⟨R,T,H,U,rn,tn,hn,un,ar,aw,ut,uo,vol,bill⟩:=data.lowDual60
  (fun i=>by have:=cap i;omega) r.trial (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.bdeg (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (etaFlex60 14) (5/6) (by unfold etaFlex60;split_ifs<;>norm_num) cov
 have q:=bill (zFlex60 14/Fintype.card I) (if pricing.useB then 1833/1000 else 2073/1000)
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q
 unfold scope60
 rcases pricing with ⟨_|_⟩ <;> norm_num [zFlex60,etaFlex60,recovery60,M,unitPrice72] at q aw vol ⊢ <;>
   linarith only [ar,aw,ut,uo,vol,q,tn,rn,hn,un]

theorem thin60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p g≤3*unitPrice72 e:=by
 by_cases critical:e=14∧g=1
 ·obtain ⟨rfl,rfl⟩:=critical
  exact thinOne67 r rfl fan
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.tariff54 cap pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (zFlex60 e) n
 unfold scope60
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>rcases pricing with ⟨_|_⟩<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[zFlex60,etaFlex60,recovery60,unitPrice72] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*zFlex60 e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>rcases pricing with ⟨_|_⟩<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[zFlex60,etaFlex60,recovery60,unitPrice72] at v ⊢<;>linarith only[v])
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem four60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15) (vg:0<d→0<g)
  (pr:g=0→ h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x∧¬X^5∣H.eval T)
  (pay:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0):
  ∀peak deep:Prop,(d=0→fan54 P Q p 5)→scope60 h B e P Q a p g≤ debt60 e d peak deep:=by
 intro peak deep fan
 obtain ⟨T,eq,no⟩:=src
 have tr:Trial h 4 P Q p (4+d):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,eq,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases hg:1< g∨0< d
 ·have hi:14≤debt60 e d peak deep:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d
   unfold debt60 unitPrice72 grossPeak72
   split_ifs<;>first | norm_num;done
                        | linarith only[show (3:ℝ)≤d by exact_mod_cast (by omega:3≤d)]
                        | linarith only[show (2:ℝ)≤d by exact_mod_cast (by omega:2≤d)]
  exact thick60 (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) (by omega) v.room he
   (by linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show debt60 e 0 peak deep=3*unitPrice72 e by simp[debt60]]
 exact thin60 (v.repair pr tr (fun _=>rfl) (by omega)) v.room he (by omega) (fan rfl)
theorem settle60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15)
  (fac:h=C (X^d)*H)
  (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d→ Nonempty (Paint P Q p H x d))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:0<d→f.map (evalRingHom 0)≠0)
  (fpay:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (test:d=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3) (third:d=3→Trial f 5 P Q p 4)
  (alt:0< d→ g=0→ quotaV h B e P Q a)
  (top:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0)
  {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (fan:X^2∣A₂∧X^4∣h.eval (C x)→d=0→fan54 P Q p 5)
  (reg:(X^2∣A₂→¬X^4∣h.eval (C x))→
    let u:ℕ:=if 2*g=0 then 1 else 0
    PatchFee h B e P Q a x (2*g) (u+1) u):
  scope60 h B e P Q a p g≤
   (if 0< d then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
     debt60 e d peak (X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0≤(if 0< d then tag60 e else 0):=by split;exact tag60nn he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 by_cases iv:0< d∧g=0
 ·rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  split_ifs with m
  ·let deep:Prop:=X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)
   have app:=paintFour60 (f:=f) (w:=4) (p:=p) (z:=zFlex60 e) (x:=x) v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
   have hs:=split51 src fac
   by_cases dd:deep
   ·exact app (makeTrial red.hd v.hit (slope4 hs pr x)) (.inl rfl) (fun _ _=>dd) (paint lo).some rfl fd (fp lo) (fpay lo) peak test third
   have no:X^1∣H.coeff 2→¬X^3∣H.eval (C x):=by
    intro y z
    apply dd
    constructor
    ·have eq:X^d*H.coeff 2=A₂:=by
      rw[←coeff_C_mul,←fac,src]
      simp[coeff_C_mul,coeff_X_pow]
     rw[pow_add,←eq]
     exact mul_dvd_mul dvd_rfl y
    rw[pow_add,fac,eval_mul,eval_C]
    exact mul_dvd_mul dvd_rfl z
   exact paintFour60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
    (makeTrial red.hd v.hit (slopeTwo63 hs no)) (.inr rfl) (by omega) (paint lo).some rfl fd (fp lo) (fpay lo) peak test third
  rw[add_zero]
  obtain ⟨T,eq,no⟩:=slope3 (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d≤3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine paintThree60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
    (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some rfl he fd (fp lo) (fpay lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0→ h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 ·rw[if_pos m]
  exact (v.four60 he (by omega) p0 fac (slope4 (split51 src fac) pr x) top peak _ (fan m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero]
 have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (regular60 (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (makeTrial v.hd v.hit (slope3 src h3))
  ?_ (fun _=>reg h3)) ?_ v.room he) nn
 all_goals split_ifs<;>intros<;>omega
end Bench
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable [pricing : Pricing72]
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.quote60 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X∣A₂) (h0:X∣h.eval (C x))
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (peak:Prop) (test:¬peak→¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 5 ∨
    ¬B6407Prefix.OrdinaryOrder (h.comp (C (C x)+X)) 5)
  (third:d₀=3→¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 5)
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  scope60 h B e P Q a p g≤
   (if 0< d₀ then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
      debt60 e d₀ peak (X^(d₀+1)∣A₂∧X^(d₀+3)∣h.eval (C x)) else 0):=by
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have div(l:0< d₀):C X∣h:=by
  rw[fac,map_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have sharp:d₀=1→¬peak→Trial f 5 P Q p 4∨Trial H 4 P Q p 3:=by
  intro d1 np
  obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  apply exactTrial64 fd red.hd v.hit _ (test np)
  rwa [←d1]
 have deg3:d₀=3→Trial f 5 P Q p 4:=by
  intro td
  obtain ⟨T,te,no⟩:=slopeExact64 (third td)
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have sm:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inr ⟨T,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],fun i=>by rw[te,v.hit]⟩
 refine v.settle60 he fac pr paint fd fp ?_ peak sharp deg3 ?_ ?_ src ?_ ?_
 ·intro hd i
  have qe:=((paint hd).some.pt i).2.1
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (regular12 N yf).1
  exact pp
 ·intro l zero α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (div l) rk kh
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
 ·intro h
  simp only[PatchFee,pow_zero,map_one,one_mul]
  by_cases l:0< d₀
  ·exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov (div l) rk kh
  exact thickFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 ·intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [fac,h0,pow_zero,map_one,one_mul] using pr
  exact slopeFan54 N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.hit
 ·intro m
  exact regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
