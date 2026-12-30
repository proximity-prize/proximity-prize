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
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
lemma uDiV [Infinite L] [Fintype I] [Nonempty I](r:Repair h B e P Q a p 4 (2*1) 0 0)(g:e=14)(c:fan54 P Q p 5):
 umF h B e P Q a p 1<=17:=by
 subst e;let M:=capW a p 1 1;have cap (i:I):3*a i+2*1+0*p i<=M i:=by unfold M capW capV;omega
 have f (i:I):2*p i<=M i:=by unfold M capW capV;omega
 have data:Inputs h B 4 14 P Q a (fun i=>a i+2) M:=by
  have d:demand a p (2*1) 0=(fun i=>a i+2):=by
   funext i;simp [demand]
  simpa only [d,pow_zero,map_one,one_mul,mul_one] using r.inputs cap
 have b:uAGQ p (5/6) (kernel P Q M):=by
  intro η;have h0:=ux5 r.trial r.pq f c (.inr (.inl rfl)) η;norm_num at h0 ⊢;exact h0
 obtain ⟨R,T,H,U,_,tn,_,_,ar,aw,ut,uo,vol,bill⟩:=data.uCV6
  (fun i=>by have:=cap i;omega) r.trial (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.bdeg (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (ue3 14) (5/6) (by norm_num[ue3]) b
 have q:=bill (ueJ 14/Fintype.card I) 2;have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q;unfold umF;norm_num [ueJ,ue3,uhc,M] at q aw vol ⊢;linarith only[ar,aw,ut,uo,vol,q,tn]
lemma thin60 [Infinite L] [Fintype I] [Nonempty I](r:Repair h B e P Q a p 4 (2*g) 0 0)(l:13<=e)(f:e<=15)(j:g<=1)(c:fan54 P Q p 5):
 umF h B e P Q a p g<=(if e=13 then 16 else if e=14 then 17 else 18):=by
 by_cases b:e=14/\g=1
 .obtain ⟨rfl,rfl⟩:=b
  exact uDiV r rfl c
 have cap (i:I):3*a i+2*g+0*p i<=capW a p g 1 i:=by unfold capW capV;omega
 have d (i:I):2*p i<=capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.uBO5 cap d c (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v;have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (ueJ e) n;unfold umF;rcases show g=0\/g=1 by omega with rfl|rfl
 .interval_cases e<;>first | exact (b ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*ueJ e by
   rw[<-mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>first | exact (b ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
lemma four60 [Infinite L] [Fintype I] [Nonempty I](b:e<=15)(k:0<d->0<g)(c:g=0-> h.map (evalRingHom 0)≠0)(f:h=C (X^d)*H)(i:∃T:L[X],T.eval 0=x/\¬X^5∣H.eval T)(pay:1< g\/0< d-> PatchFee h B e P Q a x (2*g) 1 0):
  ∀peak deep:Prop,(d=0->fan54 P Q p 5)->umF h B e P Q a p g<= debt60 e d peak deep:=by
 intro peak deep fan;obtain ⟨T,eq,no⟩:=i
 have tr:Trial h 4 P Q p (4+d):=by
  apply makeTrial v.hd v.hit;refine ⟨T,eq,?_⟩
  rwa [f,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases j:1< g\/0< d
 .have hi:14<=debt60 e d peak deep:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d;unfold debt60
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)<=d by exact_mod_cast (by omega:2<=d)]
                        | linarith only[show (3:ℝ)<=d by exact_mod_cast (by omega:3<=d)]
  exact uAXm (v.repair c tr (fun _=>rfl) (fun _=>pay j)) (by omega) v.room b
   (by linarith only[hi]) (.inr (.inr hi))
 have l:d=0:=by omega
 subst d;rw[show debt60 e 0 peak deep=(if e=13 then 16 else if e=14 then 17 else 18) by simp[debt60]]
 exact thin60 (v.repair c tr (fun _=>rfl) (by omega)) v.room b (by omega) (fan rfl)
lemma uDKy [Infinite L] [Fintype I] [Nonempty I](n:e<=15)(b:h=C (X^d)*H)(o:H.map (evalRingHom 0)≠0)(k:0< d-> Nonempty (Paint P Q p H x d))
  {f:L[X][X]}(fd:f.natDegree<=5)(fp:0<d→f.map (evalRingHom 0)≠0)(t:0<d->∀i,X^(a i)∣form f 5 (P i) (Q i))(q:Prop)(test:d=1->¬q->Trial f 5 P Q p 4\/Trial H 4 P Q p 3)(ab:d=3->Trial f 5 P Q p 4)(aa:0< d-> g=0-> quotaV h B e P Q a)(top:1< g\/0< d-> PatchFee h B e P Q a x (2*g) 1 0)
  {ad j ac:L[X]}(r:h=C ad*X^4+C j*X^2+C ac)(af:X^2∣j/\X^4∣h.eval (C x)→d=0->fan54 P Q p 5)(ag:(X^2∣j->¬X^4∣h.eval (C x))->
    let u:ℕ:=if 2*g=0 then 1 else 0
    PatchFee h B e P Q a x (2*g) (u+1) u):
  umF h B e P Q a p g<=
   (if 0< d then tag60 e else 0)+(if X^2∣j/\X^4∣h.eval (C x) then
     debt60 e d q (X^(d+1)∣j/\X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0<=(if 0< d then tag60 e else 0):=by split;exact u80 n;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce b
 by_cases iv:0< d/\g=0
 .rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo];split_ifs with m
  .let s:Prop:=X^(d+1)∣j/\X^(d+3)∣h.eval (C x)
   have ae:=uBAn (f:=f) (w:=4) (p:=p) (z:=ueJ e) (x:=x) v.toWall b o (aa lo rfl) (fun i=>((k lo).some.pt i).2.1) lo v.room n s
   have hs:=uAXR r b
   by_cases dd:s
   .exact ae (makeTrial red.hd v.hit (slope4 hs o x)) (.inl rfl) (fun _ _=>dd) (k lo).some rfl fd (fp lo) (t lo) q test ab
   have no:X^1∣H.coeff 2->¬X^3∣H.eval (C x):=by
    intro y z;apply dd;constructor
    .have eq:X^d*H.coeff 2=j:=by
      rw[<-coeff_C_mul,<-b,r];simp[coeff_C_mul,coeff_X_pow]
     rw[pow_add,<-eq];exact mul_dvd_mul dvd_rfl y
    rw[pow_add,b,eval_mul,eval_C];exact mul_dvd_mul dvd_rfl z
   exact uBAn v.toWall b o (aa lo rfl) (fun i=>((k lo).some.pt i).2.1) lo v.room n s
    (makeTrial red.hd v.hit (uDa8 hs no)) (.inr rfl) (by omega) (k lo).some rfl fd (fp lo) (t lo) q test ab
  rw[add_zero];obtain ⟨T,eq,no⟩:=slope3 (x:=x) r (fun l h=>m ⟨l,h⟩)
  rw[b,eval_mul,eval_C] at no
  have le:d<=3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine uCeg v.toWall b o (aa lo rfl) (fun i=>((k lo).some.pt i).2.1) lo v.room
    (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (k lo).some rfl n fd (fp lo) (t lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0-> h.map (evalRingHom 0)≠0:=by
   intro e;simpa only [b,show d=0 by omega,pow_zero,map_one,one_mul] using o
 by_cases m:X^2∣j/\X^4∣h.eval (C x)
 .rw[if_pos m]
  exact (v.four60 n (by omega) p0 b (slope4 (uAXR r b) o x) top q _ (af m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero];have h3:X^2∣j->¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (uDG3 (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (makeTrial v.hd v.hit (slope3 r h3))
  ?_ (fun _=>ag h3)) ?_ v.room n) nn
 all_goals split_ifs<;>intros<;>omega
end Bench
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
variable {d:Hasse (FractionRing L[X])}(N:Native (F:=L) d)
include N in
lemma Bench.uBCa [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e b g:ℕ} {P Q:I-> L[X]}
  {a p:I->ℕ} {x:L}(v:Bench h B e P Q a p x g)(he:e<=15)(w:h=C (X^b)*H)(pr:H.map (evalRingHom 0)≠0)(ab:0< b-> Nonempty (Paint P Q p H x b))
  {ag s af r:L[X]}(aa:h=C ag*X^4+C s*X^2+C af)(b0:X∣s)(h0:X∣h.eval (C x))(c:f.natDegree<=5)(fp:0<b→f.map (evalRingHom 0)≠0)(rk:X^(2*g)∣r)(y:I-> FractionRing L[X])(j:∀i,φ (Q i)*y i=φ (P i))(t:Prop)(test:¬t->¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5 \/
    ¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 5)(ae:b=3->¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5)(n:∀i,V(y i) f=V(y i) h*d.d1 (y i))(q:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g<=
   (if 0< b then tag60 e else 0)+(if X^2∣s/\X^4∣h.eval (C x) then
      debt60 e b t (X^(b+1)∣s/\X^(b+3)∣h.eval (C x)) else 0):=by
 have o(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have ac(l:0< b):C X∣h:=by
  rw[w,map_pow];exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have ad:b=1->¬t->Trial f 5 P Q p 4\/Trial H 4 P Q p 3:=by
  intro d1 np;obtain ⟨red,_,_⟩:=v.toWall.reduce w;apply uCBS c red.hd v.hit _ (test np);rwa [<-d1]
 have ah:b=3->Trial f 5 P Q p 4:=by
  intro td;obtain ⟨T,te,no⟩:=uAl6 (ae td);have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have sm:(f.eval T).rootMultiplicity 0<=4:=by
   by_contra! high
   apply no;simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5<=(f.eval T).rootMultiplicity 0 by omega)
  exact .inr ⟨T,by rwa [form_one _ _ _ c],by rwa [form_one _ _ _ c],fun i=>by rw[te,v.hit]⟩
 refine v.uDKy he w pr ab c fp ?_ t ad ah ?_ ?_ aa ?_ ?_
 .intro hd i
  have qe:=((ab hd).some.pt i).2.1;have yf:high 0 (y i):=divreg qe (by rw[j i];exact high.basic _)
  apply formPay (v.qn i) (j i) c;rw[n i];have ai:=valForm (h:=h) (k:=a i) qe (v.qn i) (j i) v.hd.le (o i);have pp:=ai.mul (usU N yf).1;exact pp
 .intro l zero α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le c v.bd v.room v.qn v.pq
   y j n q (ac l) rk o
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
 .intro h
  simp only[PatchFee,pow_zero,map_one,one_mul]
  by_cases l:0< b
  .exact verticalFix N x P Q a v.hd.le c v.bd v.room v.qn v.pq
    y j n q (ac l) rk o
  exact thickFix N x P Q a v.hd.le c v.bd v.room v.qn v.pq
   y j n q (by omega) rk o
 .intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [w,h0,pow_zero,map_one,one_mul] using pr
  exact uBNx N aa m.1 m.2 ph c v.hd.le v.pq j n v.hit
 .intro m
  exact regularFix N x P Q a v.hd.le c v.bd v.room v.qn v.pq
   y j n q aa b0 h0 m rk o (by omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
