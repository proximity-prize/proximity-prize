import ProximityPrize.SubmissionBinaryLower.FlexFanPoint68
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I->L[X]}
  {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
theorem S2b [Infinite L] [Fintype I] [Nonempty I]
 (r:Bjt h B e P Q a p 4 (2*1) 0 0) (he:e=14) (fan:ByJ P Q p 5):
 umF h B e P Q a p 1<=81/5:=by
 subst e
 let M:=AW3 a p 1 1
 have Kw (i:I):3*a i+2*1+0*p i<=M i:=by unfold M AW3 AzB;omega
 have pm (i:I):2*p i<=M i:=by unfold M AW3 AzB;omega
 have data:AqX h B 4 14 P Q a (fun i=>a i+2) M:=by
  have eq:BQo a p (2*1) 0=(fun i=>a i+2):=by
   funext i
   simp [BQo]
  simpa only [eq,pow_zero,map_one,one_mul,mul_one] using r.inputs Kw
 have cov:G2z p (5/6) (kernel P Q M):=by
  intro η
  have h0:=ux5 r.AUK r.pq pm fan (.inr (.inl rfl)) η
  norm_num at h0 ⊢
  exact h0
 obtain ⟨R,T,H,U,_,tn,_,_,ar,aw,ut,uo,vol,AAO⟩:=data.SO8
  (fun i=>by have:=Kw i;omega) r.AUK (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.Ec8 (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (ue3 14) (5/6) (by norm_num[ue3]) cov
 have q:=AAO (ueJ 14/Fintype.card I) 2
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q
 unfold umF
 norm_num [ueJ,ue3,uhc,M] at q aw vol ⊢
 linarith only [ar,aw,ut,uo,vol,q,tn]
theorem Im1 [Infinite L] [Fintype I] [Nonempty I] (r:Bjt h B e P Q a p 4 (2*g) 0 0)
 (lo:13<=e) (he:e<=15) (le:g<=1) (fan:ByJ P Q p 5):
 umF h B e P Q a p g<=(if e=13 then 16 else if e=14 then 81/5 else 18):=by
 by_cases critical:e=14/\g=1
 .obtain ⟨rfl,rfl⟩:=critical
  exact S2b r rfl fan
 have Kw (i:I):3*a i+2*g+0*p i<=AW3 a p g 1 i:=by unfold AW3 AzB;omega
 have pm (i:I):2*p i<=AW3 a p g 1 i:=by unfold AW3 AzB;omega
 have v:=r.M5d Kw pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (ueJ e) n
 unfold umF
 rcases show g=0\/g=1 by omega with rfl|rfl
 .interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*ueJ e by
   rw[<-mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
namespace CC9
variable (v:CC9 h B e P Q a p x g)
include v
theorem O06 [Infinite L] [Fintype I] [Nonempty I]
  (he:e<=15) (vg:0<d->0<g)
  (pr:g=0->h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x/\¬X^5∣H.eval T)
  (KX:1<g\/0<d->EWY h B e P Q a x (2*g) 1 0):
  ∀AY9 deep:Prop,(d=0->ByJ P Q p 5)->umF h B e P Q a p g<=Ba8 e d AY9 deep:=by
 intro AY9 deep fan
 obtain ⟨T,eq,no⟩:=src
 have tr:ABt h 4 P Q p (4+d):=by
  apply CiN v.hd v.UZ
  refine ⟨T,eq,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases hg:1<g\/0<d
 .have hi:14<=Ba8 e d AY9 deep:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d
   unfold Ba8
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)<=d by exact_mod_cast (by omega:2<=d)]
                        | linarith only[show (3:ℝ)<=d by exact_mod_cast (by omega:3<=d)]
  exact GBj (v.repair pr tr (fun _=>rfl) (fun _=>KX hg)) (by omega) v.vK he
   (by linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show Ba8 e 0 AY9 deep=(if e=13 then 16 else if e=14 then 81/5 else 18) by simp[Ba8]]
 exact Im1 (v.repair pr tr (fun _=>rfl) (by omega)) v.vK he (by omega) (fan rfl)
theorem Sk2 [Infinite L] [Fintype I] [Nonempty I]
  (he:e<=15)
  (fac:h=C (X^d)*H)
  (pr:H.map (evalRingHom 0)≠0)
  (CXO:0<d->Nonempty (D2a P Q p H x d))
  {f:L[X][X]} (fd:f.natDegree<=5) (fp:0<d→f.map (evalRingHom 0)≠0)
  (K2:0<d->∀i,X^(a i)∣form f 5 (P i) (Q i))
  (AY9:Prop) (test:d=1->¬AY9->ABt f 5 P Q p 4\/ABt H 4 P Q p 3) (AYb:d=3->ABt f 5 P Q p 4)
  (alt:0<d->g=0->DoA h B e P Q a)
  (top:1<g\/0<d->EWY h B e P Q a x (2*g) 1 0)
  {A₄ A8U AmG:L[X]} (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (fan:X^2∣A8U/\X^4∣h.eval (C x)→d=0->ByJ P Q p 5)
  (reg:(X^2∣A8U->¬X^4∣h.eval (C x))->
    let u:ℕ:=if 2*g=0 then 1 else 0
    EWY h B e P Q a x (2*g) (u+1) u):
  umF h B e P Q a p g<=
   (if 0<d then BF7 e else 0)+(if X^2∣A8U/\X^4∣h.eval (C x) then
     Ba8 e d AY9 (X^(d+1)∣A8U/\X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0<=(if 0<d then BF7 e else 0):=by split;exact u80 he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toCjw.reduce fac
 by_cases iv:0<d/\g=0
 .rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  split_ifs with m
  .let deep:Prop:=X^(d+1)∣A8U/\X^(d+3)∣h.eval (C x)
   have app:=M19 (f:=f) (w:=4) (p:=p) (z:=ueJ e) (x:=x) v.toCjw fac pr (alt lo rfl) (fun i=>((CXO lo).some.pt i).2.1) lo v.vK he deep
   have hs:=GBi src fac
   by_cases dd:deep
   .exact app (CiN red.hd v.UZ (EsG hs pr x)) (.inl rfl) (fun _ _=>dd) (CXO lo).some rfl fd (fp lo) (K2 lo) AY9 test AYb
   have no:X^1∣H.coeff 2->¬X^3∣H.eval (C x):=by
    intro y z
    apply dd
    constructor
    .have eq:X^d*H.coeff 2=A8U:=by
      rw[<-coeff_C_mul,<-fac,src]
      simp[coeff_C_mul,coeff_X_pow]
     rw[pow_add,<-eq]
     exact mul_dvd_mul dvd_rfl y
    rw[pow_add,fac,eval_mul,eval_C]
    exact mul_dvd_mul dvd_rfl z
   exact M19 v.toCjw fac pr (alt lo rfl) (fun i=>((CXO lo).some.pt i).2.1) lo v.vK he deep
    (CiN red.hd v.UZ (Swo hs no)) (.inr rfl) (by omega) (CXO lo).some rfl fd (fp lo) (K2 lo) AY9 test AYb
  rw[add_zero]
  obtain ⟨T,eq,no⟩:=LYc (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d<=3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine SVp v.toCjw fac pr (alt lo rfl) (fun i=>((CXO lo).some.pt i).2.1) lo v.vK
    (CiN (w:=3-d) red.hd v.UZ ⟨T,eq,?_⟩) (by omega) (CXO lo).some rfl he fd (fp lo) (K2 lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0->h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A8U/\X^4∣h.eval (C x)
 .rw[if_pos m]
  exact (v.O06 he (by omega) p0 fac (EsG (GBi src fac) pr x) top AY9 _ (fan m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero]
 have h3:X^2∣A8U->¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (Sij (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (CiN v.hd v.UZ (LYc src h3))
  ?_ (fun _=>reg h3)) ?_ v.vK he) nn
 all_goals split_ifs<;>intros<;>omega
end CC9
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem CC9.uBCa [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e APg g:ℕ} {P Q:I->L[X]}
  {a p:I->ℕ} {x:L} (v:CC9 h B e P Q a p x g)
  (he:e<=15)
  (fac:h=C (X^APg)*H) (pr:H.map (evalRingHom 0)≠0)
  (CXO:0<APg->Nonempty (D2a P Q p H x APg))
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (b0:X∣A8U) (h0:X∣h.eval (C x))
  (fd:f.natDegree<=5) (fp:0<APg→f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I->FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (AY9:Prop) (test:¬AY9->¬ucD.AE8 (f.comp (C (C x)+X)) 5 \/
    ¬ucD.AE8 (h.comp (C (C x)+X)) 5)
  (AYb:APg=3->¬ucD.AE8 (f.comp (C (C x)+X)) 5)
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g<=
   (if 0<APg then BF7 e else 0)+(if X^2∣A8U/\X^4∣h.eval (C x) then
      Ba8 e APg AY9 (X^(APg+1)∣A8U/\X^(APg+3)∣h.eval (C x)) else 0):=by
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have div(l:0<APg):C X∣h:=by
  rw[fac,map_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have WW:APg=1->¬AY9->ABt f 5 P Q p 4\/ABt H 4 P Q p 3:=by
  intro d1 np
  obtain ⟨red,_,_⟩:=v.toCjw.reduce fac
  apply M7b fd red.hd v.UZ _ (test np)
  rwa [<-d1]
 have K3:APg=3->ABt f 5 P Q p 4:=by
  intro td
  obtain ⟨T,te,no⟩:=JrI (AYb td)
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have sm:(f.eval T).rootMultiplicity 0<=4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5<=(f.eval T).rootMultiplicity 0 by omega)
  exact .inr ⟨T,by rwa [Dm3 _ _ _ fd],by rwa [Dm3 _ _ _ fd],fun i=>by rw[te,v.UZ]⟩
 refine v.Sk2 he fac pr CXO fd fp ?_ AY9 WW K3 ?_ ?_ src ?_ ?_
 .intro hd i
  have qe:=((CXO hd).some.pt i).2.1
  have yf:high 0 (y i):=Bx9 qe (by rw[ye i];exact high.basic _)
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have RA:=DPk (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=RA.mul (usU N yf).1
  exact pp
 .intro l zero α
  obtain ⟨A,_,deg,KX⟩:=Epl N α P Q a v.hd.le fd v.bd v.vK v.qn v.pq
   y ye slo Abh (div l) rk kh
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using KX⟩
 .intro h
  simp only[EWY,pow_zero,map_one,one_mul]
  by_cases l:0<APg
  .exact Epl N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq
    y ye slo Abh (div l) rk kh
  exact LK1 N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq
   y ye slo Abh (by omega) rk kh
 .intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [fac,h0,pow_zero,map_one,one_mul] using pr
  exact M5W N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.UZ
 .intro m
  exact OfQ N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq
   y ye slo Abh src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
