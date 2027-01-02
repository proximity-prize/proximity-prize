import ProximityPrize.SubmissionBinaryLower.FlexFanPoint68
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
/-- The abl cNF mass has total aed at most four at the
    aZL DJ and aZL unit mass at most five sixths.  At order
    one of the denominator the degree of B aoM the unmarked mass. -/
theorem mLG [Infinite L] [Fintype I] [Nonempty I]
 (r:aCt h B e P Q a p 4 (2*1) 0 0) (he:e=14) (fan:aHz P Q p 5):
 umF h B e P Q a p 1≤33/2:=by
 subst e
 let M:=ad6 a p 1 1
 have cap (i:I):3*a i+2*1+0*p i≤M i:=by unfold M ad6 aoi;omega
 have pm (i:I):2*p i≤M i:=by unfold M ad6 aoi;omega
 have data:aiO h B 4 14 P Q a (fun i=>a i+2) M:=by
  have eq:azl a p (2*1) 0=(fun i=>a i+2):=by
   funext i
   simp [azl]
  simpa only [eq,pow_zero,map_one,one_mul,mul_one] using r.inputs cap
 have cov:diY p (5/6) (kernel P Q M):=by
  intro η
  have h0:=ux5 r.aln r.pq pm fan (.inr (.inl rfl)) η
  norm_num at h0 ⊢
  exact h0
 obtain ⟨R,T,H,U,_,tn,_,_,ar,aw,ut,uo,vol,OZ⟩:=data.l1C
  (fun i=>by have:=cap i;omega) r.aln (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.bdeg (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (ue3 14) (5/6) (by norm_num[ue3]) cov
 have q:=OZ (UT 14/Fintype.card I) 2
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q
 unfold umF
 norm_num [UT,ue3,uhc,M] at q aw vol ⊢
 linarith only [ar,aw,ut,uo,vol,q,tn]

theorem eDe [Infinite L] [Fintype I] [Nonempty I] (r:aCt h B e P Q a p 4 (2*g) 0 0)
 (lo:13≤e) (he:e≤15) (le:g≤1) (fan:aHz P Q p 5):
 umF h B e P Q a p g≤(if e=13 then 269/20 else if e=14 then 33/2 else 18):=by
 by_cases critical:e=14∧g=1
 ·obtain ⟨rfl,rfl⟩:=critical
  exact mLG r rfl fan
 have cap (i:I):3*a i+2*g+0*p i≤ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have pm (i:I):2*p i≤ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have v:=r.hSO cap pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (ue3 e) (UT e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (UT e) n
 unfold umF
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[UT,ue3,uhc] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(UT e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*UT e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[UT,ue3,uhc] at v ⊢<;>linarith only[v])
namespace aNz
variable (v:aNz h B e P Q a p x g)
include v
theorem i8u [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15) (vg:0<d→0<g)
  (pr:g=0→ h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x∧¬X^5∣H.eval T)
  (pay:1< g∨0< d→ b0f h B e P Q a x (2*g) 1 0):
  ∀amH deep:Prop,(d=0→aHz P Q p 5)→umF h B e P Q a p g≤ ax5 e d amH deep:=by
 intro amH deep fan
 obtain ⟨T,eq,no⟩:=src
 have tr:KO h 4 P Q p (4+d):=by
  apply a4T v.hd v.hit
  refine ⟨T,eq,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases hg:1< g∨0< d
 ·have hi:13≤ax5 e d amH deep:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d
   unfold ax5
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)≤d by exact_mod_cast (by omega:2≤d)]
                        | linarith only[show (3:ℝ)≤d by exact_mod_cast (by omega:3≤d)]
  exact cN1 (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) (by omega) v.room he
   (by split <;> linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show ax5 e 0 amH deep=(if e=13 then 269/20 else if e=14 then 33/2 else 18) by simp[ax5]]
 exact eDe (v.repair pr tr (fun _=>rfl) (by omega)) v.room he (by omega) (fan rfl)
theorem mmy [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15)
  (fac:h=C (X^d)*H)
  (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d→ Nonempty (bIo P Q p H x d))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:0<d→f.map (evalRingHom 0)≠0)
  (fpay:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (amH:Prop) (test:d=1→¬amH→KO f 5 P Q p 4∨KO H 4 P Q p 3) (third:d=3→KO f 5 P Q p 4)
  (alt:0< d→ g=0→ bAL h B e P Q a)
  (top:1< g∨0< d→ b0f h B e P Q a x (2*g) 1 0)
  {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (fan:X^2∣A₂∧X^4∣h.eval (C x)→d=0→aHz P Q p 5)
  (reg:(X^2∣A₂→¬X^4∣h.eval (C x))→
    let u:ℕ:=if 2*g=0 then 1 else 0
    b0f h B e P Q a x (2*g) (u+1) u):
  umF h B e P Q a p g≤
   (if 0< d then aq5 e - (if X^2∣A₂∧X^4∣h.eval (C x) then 0 else bY1 e) else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
     ax5 e d amH (X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0≤(if 0< d then aq5 e else 0):=by split;exact u80 he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 by_cases iv:0< d∧g=0
 ·rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
  ·rw[if_pos m,if_pos m,sub_zero]
   let deep:Prop:=X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)
   have app:=hOy (f:=f) (w:=4) (p:=p) (z:=UT e) (x:=x) v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
   have hs:=dr6 src fac
   by_cases dd:deep
   ·exact app (a4T red.hd v.hit (ce5 hs pr x)) (.inl rfl) (fun _ _=>dd) (paint lo).some rfl fd (fp lo) (fpay lo) amH test third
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
   exact hOy v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
    (a4T red.hd v.hit (mE6 hs no)) (.inr rfl) (by omega) (paint lo).some rfl fd (fp lo) (fpay lo) amH test third
  simp only[if_neg m,add_zero]
  obtain ⟨T,eq,no⟩:=fzh (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d≤3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine l9x v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
    (a4T (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some rfl he fd (fp lo) (fpay lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0→ h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 ·simp only[if_pos m,sub_zero]
  exact (v.i8u he (by omega) p0 fac (ce5 (dr6 src fac) pr x) top amH _ (fan m)).trans
   (le_add_of_nonneg_left nn)
 simp only[if_neg m,add_zero]
 have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 by_cases h:0<d
 ·have hg:0<g:=by omega
  rw[if_pos h]
  refine cN1 (v.repair (u:=0) (c:=0+1) p0 (a4T v.hd v.hit (fzh src h3)) (fun _=>rfl) ?_) hg v.room he ?_ (.inl le_rfl)
  ·intro _;simpa only [show ¬2*g=0 by omega,if_false] using reg h3
  ·unfold bY1;linarith only[u80 (e:=e) he]
 rw[if_neg h]
 rw[if_neg h] at nn
 refine le_trans (mjn (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (a4T v.hd v.hit (fzh src h3))
  ?_ (fun _=>reg h3)) ?_ v.room he) nn
 all_goals split_ifs<;>intros<;>omega
end aNz
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
include N in
theorem aNz.fxM [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:aNz h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (bIo P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X∣A₂) (h0:X∣h.eval (C x))
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (amH:Prop) (test:¬amH→¬Ew.Oi (f.comp (C (C x)+X)) 5 ∨
    ¬Ew.Oi (h.comp (C (C x)+X)) 5)
  (third:d₀=3→¬Ew.Oi (f.comp (C (C x)+X)) 5)
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤
   (if 0< d₀ then aq5 e - (if X^2∣A₂∧X^4∣h.eval (C x) then 0 else bY1 e) else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
      ax5 e d₀ amH (X^(d₀+1)∣A₂∧X^(d₀+3)∣h.eval (C x)) else 0):=by
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have div(l:0< d₀):C X∣h:=by
  rw[fac,map_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have sharp:d₀=1→¬amH→KO f 5 P Q p 4∨KO H 4 P Q p 3:=by
  intro d1 np
  obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  apply hVb fd red.hd v.hit _ (test np)
  rwa [←d1]
 have deg3:d₀=3→KO f 5 P Q p 4:=by
  intro td
  obtain ⟨T,te,no⟩:=fvk (third td)
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have sm:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inr ⟨T,by rwa [bro _ _ _ fd],by rwa [bro _ _ _ fd],fun i=>by rw[te,v.hit]⟩
 refine v.mmy he fac pr paint fd fp ?_ amH sharp deg3 ?_ ?_ src ?_ ?_
 ·intro hd i
  have qe:=((paint hd).some.pt i).2.1
  have yf:high 0 (y i):=aGk qe (by rw[ye i];exact high.basic _)
  apply bzY (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=bh9 (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 ·intro l zero α
  obtain ⟨A,_,deg,pay⟩:=ctp N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (div l) rk kh
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
 ·intro h
  simp only[b0f,pow_zero,map_one,one_mul]
  by_cases l:0< d₀
  ·exact ctp N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov (div l) rk kh
  exact fUn N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 ·intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [fac,h0,pow_zero,map_one,one_mul] using pr
  exact hSH N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.hit
 ·intro m
  exact iBb N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
