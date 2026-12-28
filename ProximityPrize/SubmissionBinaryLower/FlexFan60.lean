import ProximityPrize.SubmissionBinaryLower.FlexFanPoint68
set_option linter.all false
set_option Elab.async false
section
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
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
/-- The same projected mass has total contact at most four at the
    marked point and marked unit mass at most five sixths.  At order
    one of the denominator the degree of B bounds the unmarked mass. -/
theorem uDiV [Infinite L] [Fintype I] [Nonempty I]
 (r:Repair h B e P Q a p 4 (2*1) 0 0) (he:e=14) (fan:fan54 P Q p 5):
 umF h B e P Q a p 1≤17:=by
 subst e
 let M:=capW a p 1 1
 have cap (i:I):3*a i+2*1+0*p i≤M i:=by unfold M capW capV;omega
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have data:Inputs h B 4 14 P Q a (fun i=>a i+2) M:=by
  have eq:demand a p (2*1) 0=(fun i=>a i+2):=by
   funext i
   simp [demand]
  simpa only [eq,pow_zero,map_one,one_mul,mul_one] using r.inputs cap
 have cov:uAGQ p (5/6) (kernel P Q M):=by
  intro η
  have h0:=ux5 r.trial r.pq pm fan (.inr (.inl rfl)) η
  norm_num at h0 ⊢
  exact h0
 obtain ⟨R,T,H,U,_,tn,_,_,ar,aw,ut,uo,vol,bill⟩:=data.uCV6
  (fun i=>by have:=cap i;omega) r.trial (V:=2) (fun _=>rfl) (.inr rfl)
  (le_refl 2) r.bdeg (r.extra (by decide)).2 (fun i=>by simpa using r.raw i)
  (ue3 14) (5/6) (by norm_num[ue3]) cov
 have q:=bill (ueJ 14/Fintype.card I) 2
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at q
 unfold umF
 norm_num [ueJ,ue3,uhc,M] at q aw vol ⊢
 linarith only [ar,aw,ut,uo,vol,q,tn]

theorem thin60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 umF h B e P Q a p g≤(if e=13 then 16 else if e=14 then 17 else 18):=by
 by_cases critical:e=14∧g=1
 ·obtain ⟨rfl,rfl⟩:=critical
  exact uDiV r rfl fan
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.uBO5 cap pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (ueJ e) n
 unfold umF
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*ueJ e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>first | exact (critical ⟨rfl,rfl⟩).elim | (norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v])
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem four60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15) (vg:0<d→0<g)
  (pr:g=0→ h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x∧¬X^5∣H.eval T)
  (pay:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0):
  ∀peak deep:Prop,(d=0→fan54 P Q p 5)→umF h B e P Q a p g≤ debt60 e d peak deep:=by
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
   unfold debt60
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)≤d by exact_mod_cast (by omega:2≤d)]
                        | linarith only[show (3:ℝ)≤d by exact_mod_cast (by omega:3≤d)]
  exact uAXm (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) (by omega) v.room he
   (by linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show debt60 e 0 peak deep=(if e=13 then 16 else if e=14 then 17 else 18) by simp[debt60]]
 exact thin60 (v.repair pr tr (fun _=>rfl) (by omega)) v.room he (by omega) (fan rfl)
theorem uDKy [Infinite L] [Fintype I] [Nonempty I]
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
  umF h B e P Q a p g≤
   (if 0< d then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
     debt60 e d peak (X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)) else 0):=by
 have nn:0≤(if 0< d then tag60 e else 0):=by split;exact u80 he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 by_cases iv:0< d∧g=0
 ·rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  split_ifs with m
  ·let deep:Prop:=X^(d+1)∣A₂∧X^(d+3)∣h.eval (C x)
   have app:=uBAn (f:=f) (w:=4) (p:=p) (z:=ueJ e) (x:=x) v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
   have hs:=uAXR src fac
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
   exact uBAn v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
    (makeTrial red.hd v.hit (uDa8 hs no)) (.inr rfl) (by omega) (paint lo).some rfl fd (fp lo) (fpay lo) peak test third
  rw[add_zero]
  obtain ⟨T,eq,no⟩:=slope3 (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d≤3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine uCeg v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
    (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some rfl he fd (fp lo) (fpay lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0→ h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 ·rw[if_pos m]
  exact (v.four60 he (by omega) p0 fac (slope4 (uAXR src fac) pr x) top peak _ (fan m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero]
 have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (uDG3 (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (makeTrial v.hd v.hit (slope3 src h3))
  ?_ (fun _=>reg h3)) ?_ v.room he) nn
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
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.uBCa [Infinite L] {I:Type} [Fintype I] [Nonempty I]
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
  (peak:Prop) (test:¬peak→¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5 ∨
    ¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 5)
  (third:d₀=3→¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5)
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤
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
  apply uCBS fd red.hd v.hit _ (test np)
  rwa [←d1]
 have deg3:d₀=3→Trial f 5 P Q p 4:=by
  intro td
  obtain ⟨T,te,no⟩:=uAl6 (third td)
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have sm:(f.eval T).rootMultiplicity 0≤4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(f.eval T).rootMultiplicity 0 by omega)
  exact .inr ⟨T,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],fun i=>by rw[te,v.hit]⟩
 refine v.uDKy he fac pr paint fd fp ?_ peak sharp deg3 ?_ ?_ src ?_ ?_
 ·intro hd i
  have qe:=((paint hd).some.pt i).2.1
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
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
  exact uBNx N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.hit
 ·intro m
  exact regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
theorem uCCr {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(5/6)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤5/6*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0≤w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i≤r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))≤(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i≤_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem uCCt [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) {K:ℕ} (kp:0<K) (bd:∀i,p i=1→a i≤K) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*((K:ℝ)+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov0:=ux5 trial v.pq pm sh (.inr (.inl rfl))
 norm_num at cov0
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤5/6*((K:ℝ)+(V:ℝ)/3):=by
  rw[eq] at cov0
  exact uCCr (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln (by
     intro i hp
     exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd i hp) _)) (by positivity) cov0
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
end Inputs
theorem uCCs {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(3/4)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤3/4*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0≤w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i≤r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))≤(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i≤_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem uCCu [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) {K:ℕ} (kp:0<K) (bd:∀i,p i=1→a i≤K) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(3/4)+((c:ℝ)-6*η)*(3/4*((K:ℝ)+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov0:=ux5 trial v.pq pm sh (.inr (.inr (.inl rfl)))
 norm_num at cov0
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤3/4*((K:ℝ)+(V:ℝ)/3):=by
  rw[eq] at cov0
  exact uCCs (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln (by
     intro i hp
     exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd i hp) _)) (by positivity) cov0
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem uCCy [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) (bd:∀i,p i=1→a i≤2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(3/4)+((c:ℝ)-6*η)*(3/4*(2+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).uCCu (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (K:=2) (by decide) (fun i=>bd i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem uDh1 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) (bd:∀i,p i=1→a i≤4) (pos:∀i,0<M i)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(4+V/3))
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.uCCt pos pm sh (K:=4) (by decide) bd r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
theorem uBlv [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (bd:∀i,p i=1→a i≤4) (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 umF h B e P Q a p g≤6:=by
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.uDh1 cap pm fan bd (by intro i;unfold capW;omega)
   (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (ueJ e) n
 unfold umF
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v]
 rw[mul_add,show 6*(ueJ e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*ueJ e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>norm_num[ueJ,ue3,uhc] at v ⊢<;>linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
