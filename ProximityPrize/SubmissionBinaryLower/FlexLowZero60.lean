import ProximityPrize.SubmissionBinaryLower.FlexLowBound60
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]} {e g d w:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
variable [pricing : Pricing72]
def lowScope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+recovery60 e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
theorem lowBill60 (e:ℕ) (u:13≤e) (v:e≤15):
 6*zFlex60 e-(e:ℝ)-(6*zFlex60 e-(e:ℝ)-3*unitPrice72 e)≤(3*unitPrice72 e):=by
 linarith
set_option maxHeartbeats 5000000 in
/-- The scaled volume bound uses V = 2g + 3d. In the zero branch
    V ≥ 3 and the degree-five trial bounds the hit mass by two.
    In the positive branch V ≥ 5 and the auxiliary polynomial bounds
    the volume by e. The unscaled volume controls VU in both branches. -/
private theorem highVertical63 {S R T A U ρ F:ℝ} (he:13≤e) (hi:e≤15) (hd:0<d) (rn:0≤R)
 (nn:0≤F) (ar:A≤R) (aw:A≤w) (ut:U≤T) (uo:U≤ρ)
 (kind:(w=1∧ρ=1)∨(w=4∧ρ=1/2)) (atZero:g=0→A≤2)
 (vol:3*R+(2*(g:ℝ)+3*d)*T≤(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*A+recovery60 e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S+(6*zFlex60 e-(e:ℝ)-3*unitPrice72 e)*d≤lowCorePrice62 e+F:=by
 have vn:0≤2*(g:ℝ)+3*d:=by positivity
 have vu:=mul_le_mul_of_nonneg_left ut vn
 have vp:=mul_le_mul_of_nonneg_left uo vn
 have gd:(1:ℝ)≤d:=by exact_mod_cast hd
 have gn:0≤(g:ℝ):=by positivity
 by_cases zero:g=0
 ·subst g
  have bx:=mul_le_mul_of_nonneg_left vol vn
  have floor:=mul_le_mul_of_nonneg_right (show 3≤2*((0:ℕ):ℝ)+3*d by norm_num;omega) rn
  have marked:=atZero rfl
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·have b:=bd (39/100*(2*((0:ℕ):ℝ)+3*d))
   interval_cases e <;> rcases pricing with ⟨_|_⟩ <;>
    norm_num[unitPrice72,lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vol bx aw vp vu floor ⊢ <;>
    linarith only[b,ar,aw,bx,vp,nn,gd,floor,vol,vu,rn]
  have b:=bd (1/2*(2*((0:ℕ):ℝ)+3*d))
  interval_cases e <;> rcases pricing with ⟨_|_⟩ <;>
   norm_num[unitPrice72,lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vol bx vp vu floor ⊢ <;>
   linarith only[b,ar,marked,bx,vp,nn,gd,floor,vol,vu,rn]
 have go:(1:ℝ)≤g:=by exact_mod_cast (by omega:1≤g)
 rw[if_neg zero] at vol
 have bx:=mul_le_mul_of_nonneg_left vol vn
 have floor:=mul_le_mul_of_nonneg_right (show 5≤2*(g:ℝ)+3*d by linarith only[go,gd]) rn
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=bd (39/100*(2*(g:ℝ)+3*d))
  interval_cases e <;> rcases pricing with ⟨_|_⟩ <;>
   norm_num[unitPrice72,lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vol bx aw ⊢ <;>
   linarith only[b,ar,aw,bx,vp,nn,go,gd,floor,vol,vu,rn]
 have b:=bd (3/4*(2*(g:ℝ)+3*d))
 interval_cases e <;> rcases pricing with ⟨_|_⟩ <;>
  norm_num[unitPrice72,lowCorePrice62,recovery60,zFlex60,etaFlex60] at b vol bx aw ⊢ <;>
  linarith only[b,ar,aw,bx,vp,nn,go,gd,floor,vol,vu,rn]

theorem Bench.lowCore60 (v:Bench h B e P Q a p x g)
  (he:e≤15) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (tr:Trial H 4 P Q p w) (pos:0<d∨0<g)
  {ρ F:ℝ} (nn:0≤F)
  (kind:(w=1∧ρ=1)∨(w=2∧ρ=5/6∧d=0∧fan54 P Q p 5) ∨
   (w=3∧ρ=1/2∧d=0∧lowBase60 e≤lowCorePrice62 e+F∧shared53 P Q p) ∨
   (w=4∧ρ=1/2∧(lowBase60 e+unitPrice72 e≤lowCorePrice62 e+F∨0<d)∧shared53 P Q p))
  (fd:f.natDegree≤5)
  (fp:0<d→f.map (evalRingHom 0)≠0)
  (fa:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (via:0<d→w=4→Trial f 5 P Q p 2):
  lowScope60 h B e P Q a p g≤lowCorePrice62 e+F+(3*unitPrice72 e)*d:=by
 obtain ⟨u,eq,rc⟩:=v.toWall.reduce fac
 let M:=capW a p g 0
 let V:=2*g+3*d
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have mp (i:I):0<M i:=by unfold M capW capV;have:=eq i;omega
 have raw (i:I):X^(3*shade a d i+V)∣form B e (P i) (Q i):=by
  apply dvd_trans _ (v.raw i)
  apply pow_dvd_pow
  unfold V
  have:=eq i
  omega
 have data:Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+V) M:=by
  refine ⟨u.hd.le,u.hn,u.bd,u.rn,.inl pr,u.qn,u.pq,u.fn,u.eq,?_,?_⟩
  ·intro i
   unfold M capW capV V
   have:=eq i
   omega
  intro i
  refine ⟨B,v.bd,by simp,fun _=>rfl,?_⟩
  intro j _
  rw[show 2*shade a d j+(shade a d j+V)=3*shade a d j+V by omega]
  exact raw j
 have cov:lowCover60 p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,_,_,sh⟩|⟨_,rfl,_,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i≤M i by have:=pm i;omega) η
  ·have r:=cover54 tr v.pq pm fan (.inr (.inl rfl)) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=cover54 tr v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=zFlex60 e/Fintype.card I
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+recovery60 e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have zn:z*Fintype.card I=zFlex60 e:=div_mul_cancel₀ _ n
 have transfer (r:S+(6*zFlex60 e-(e:ℝ)-3*unitPrice72 e)*d≤lowCorePrice62 e+F):lowScope60 h B e P Q a p g≤
    lowCorePrice62 e+F+(3*unitPrice72 e)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold lowScope60
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at zn
  linarith only[r,congrArg (fun t:ℝ=>t*d) zn,mul_le_mul_of_nonneg_right
    (lowBill60 e v.room he) (Nat.cast_nonneg (α:=ℝ) d)]
 apply transfer
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 have en:(0:ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split_ifs<;>norm_num
 by_cases gg:0<g
 ·obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,ut,uo,vol,bd⟩:=data.lowDual60 mp tr ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (etaFlex60 e) ρ en cov
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T≤e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases wide:0<d
  ·refine highVertical63 (g:=g) v.room he wide rn nn ar aw ut uo ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[zn] at b
   unfold S
   linarith only[b]
  have flat:(6*zFlex60 e-(e:ℝ)-3*unitPrice72 e)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[flat,add_zero]
  refine lowPositive60 gg v.room he rn an ar tn ut (D:=3*d) (by positivity) vo aw uo nn ?_ ?_
  ·rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,hf,_⟩|⟨rfl,rfl,hf|hd,_⟩
   ·exact .inl ⟨by norm_num,rfl⟩
   ·exact .inr (.inl ⟨by norm_num,rfl⟩)
   ·exact .inr (.inr (.inl ⟨by norm_num,rfl,hf⟩))
   ·exact .inr (.inr (.inr ⟨by norm_num,rfl,hf⟩))
   omega
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold S
  linarith only[b]
 have hd:0<d:=by omega
 have pay(i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (fa hd i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.lowProjectedPair67 mp tr ks (.inl rfl)
   (show d≤V by unfold V;omega) fd (fp hd) pay (etaFlex60 e) ρ en cov
 have g0:g=0:=by omega
 have he':=v.room
 refine highVertical63 (g:=g) he' he hd rn nn ar aw ut uo ?_ ?_ ?_ ?_
 ·rcases kind with h|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases kind with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  ·omega
  refine via2 ⟨f,fd,?_,via hd u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i≤a i)) (fa hd i)
 ·rw[g0]
  norm_num at vol ⊢
  linarith only[vol]
 intro l
 have b:=bd z l
 rw[zn] at b
 unfold V at b
 unfold S
 push_cast at b
 linarith only[b]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
theorem slopeTwo60 {A B D:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (thin:¬(X∣B∧X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dv=>thin ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) bad⟩⟩
 rw[walk51 src] at dv
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3≤4)) A)).mp ((dvd_add_right bad).mp dv)
 rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]
theorem altFee60 {A B D T:L[X]} {n:ℕ}
  (src:h=C A*X^4+C B*X^2+C D)
  (le:n≤3) (thin:¬X^n∣B):
  ∃R:L[X],X^2∣R-T∧¬X^(n+4)∣h.eval R:=by
 by_cases yes:X^(n+4)∣h.eval T
 case neg=>exact ⟨T,by rw[sub_self];exact dvd_zero _,yes⟩
 refine ⟨T+X^2,by rw[add_sub_cancel_left],fun d=>thin ?_⟩
 rw[walk51 src,←pow_mul,←pow_mul] at d
 have b:X^(n+4)∣B*X^(2*2):=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:n+4≤2*4)) A)).mp
   ((dvd_add_right yes).mp d)
 rw[pow_add] at b
 exact (mul_dvd_mul_iff_right (pow_ne_zero 4 X_ne_zero)).mp b
theorem nearFee60 {A B D T:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (h3:¬(X^2∣B∧X^4∣h.eval (C x))) (tx:T.eval 0=x):
  ∃R:L[X],X^2∣R-T∧¬X^6∣h.eval R:=by
 by_cases y:X^2∣B
 case neg=>exact altFee60 src (by decide) y
 refine ⟨T,by rw[sub_self];exact dvd_zero _,fun d=>h3 ⟨y,?_⟩⟩
 have t:X∣T-C x:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,tx,eval_C,sub_self]
 have c:=walk51 src (C x) (T-C x)
 rw[add_sub_cancel] at c
 have u: X^4∣h.eval T:=(pow_dvd_pow _ (by decide:4≤6)).trans d
 rw[c] at u
 apply (dvd_add_left (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd t 4) A) ?_)).mp u
 rw[show (4:ℕ)=2+2 from rfl,pow_add]
 exact mul_dvd_mul y (pow_dvd_pow_of_dvd t 2)
theorem liftFee60 {w n:ℕ}
  (hd:h.natDegree=4) (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0) (sh:shared53 P Q p)
  (up:∀T:L[X],T.eval 0=x→∃R:L[X],X^2∣R-T∧¬X^(n+1)∣h.eval R):
  Route54 h 4 P Q p w ((n:ℝ)/2):=by
 refine .inr ⟨by positivity,?_⟩
 intro i hi
 have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at hi
 have nz:(Q i).eval 0≠0:=by
  rcases pq i with o|o
  ·exact right_ne_zero_of_mul (e ▸ o)
  exact o
 have cop:IsCoprime (Q i) (X^2):=by
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  exact irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nz)
 obtain ⟨a,b,eq⟩:=cop
 let T:=a*P i
 have t:X^2∣T*Q i-P i:=⟨-b*P i,by
  unfold T
  linear_combination P i*eq⟩
 have tx:T.eval 0=x:=by
  have d:X∣T*Q i-P i:=(dvd_pow_self _ (by decide:2≠0)).trans t
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,sub_eq_zero,e] at d
  exact mul_right_cancel₀ nz d
 obtain ⟨R,rt,no⟩:=up T tx
 have hn:h.eval R≠0:=by intro hz;exact no (hz ▸ dvd_zero _)
 have hc:(h.eval R).rootMultiplicity 0≤ n:=by
  by_contra! h
  apply no
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp h
 refine ⟨R,by rwa [form_one _ _ _ hd.le],?_,?_⟩
 ·rw[form_one _ _ _ hd.le]
  linarith only[show ((h.eval R).rootMultiplicity 0:ℝ)≤n by exact_mod_cast hc]
 intro j hj
 apply (IsCoprime.symm (show IsCoprime (Q i) (X^2) from ⟨a,b,eq⟩)).dvd_of_dvd_mul_left
 rw[show Q i*(R*Q j-P j)=(R-T)*(Q i*Q j)+(T*Q i-P i)*Q j+(P i*Q j-Q i*P j) by ring]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_left rt _) (dvd_mul_of_dvd_left t _)) (sh i j hi hj)
variable [pricing : Pricing72]
def lowMarker60 (e d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):ℝ:=
 if d=0∧X^2∣A₂∧X^4∣h.eval (C x) then (if X^3∣A₂ then 23 else unitPrice72 e) else 0
theorem lowMarkerNN60 (e d:ℕ) (A₂:L[X]) (h:BiPoly L) (x:L):
 0≤lowMarker60 e d A₂ h x:=by unfold lowMarker60 unitPrice72;split_ifs<;>norm_num
theorem lowOne60 (r:Repair h B e P Q a p 1 0 0 0):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split_ifs<;>norm_num)
 unfold lowScope60 lowCorePrice62
 by_cases he:e=13
 ·simp only[if_pos he,etaFlex60,zFlex60] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·unfold etaFlex60 zFlex60 at q ⊢;split_ifs at q ⊢<;>norm_num at q ⊢<;>linarith only[q]
theorem lowZero60 {k:ℕ} {W F:ℝ} {u:ℕ}
 (r:Repair h B e P Q a p w 0 c u) (hc:c≤2)
 (fan:fan54 P Q p k) (nk:k=1∨k=5∨k=3∨k=2)
 (route:Route54 h 4 P Q p w W)
 (fee:3*(etaFlex60 e)^2*((k:ℝ)/(k+1))+(6*etaFlex60 e-(c:ℝ))*W+4*u≤F):
 lowScope60 h B e P Q a p 0≤F:=by
 have cap (i:I):3*a i+0+c*p i≤capW a p 0 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff54 cap pm fan nk route (etaFlex60 e) (zFlex60 e/Fintype.card I)
  (by unfold etaFlex60;split_ifs<;>linarith only[show (c:ℝ)≤2 by exact_mod_cast hc])
 norm_num[lowScope60] at q ⊢
 linarith only[q,fee]

theorem lowSimple66 (r:Repair h B e P Q a p 2 0 0 0)
 (fan:fan54 P Q p 3) (bd:∀i,p i=1→a i≤2):
 lowScope60 h B e P Q a p 0≤lowCorePrice62 e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have v:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=v.fanZero71 pm fan bd r.trial (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split_ifs<;>norm_num)
 have k:3*(etaFlex60 e)^2*(3/4)+6*etaFlex60 e*(3/4*2)≤lowCorePrice62 e:=by
  unfold etaFlex60 lowCorePrice62;split_ifs<;>norm_num
 norm_num[lowScope60] at q ⊢
 linarith only[q,k]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
