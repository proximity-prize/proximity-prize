import ProximityPrize.SubmissionBinaryLower.DarbouxOrder53
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false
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
def lowCharge (_z:ℝ):ℝ:=173/4
def lowScope (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ) (z:ℝ):ℝ:=
 let n:ℝ:=Fintype.card I
 let η:=z*1413/2000-3
 6*(z/n)*(∑i,(a i:ℝ))+
 6*(z/n)*η*(∑i,(p i:ℝ))+
 (38/3+4*z*(1-1413/2000)-2*(e:ℝ)/3)*(g:ℝ)-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*(z/n)^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
private theorem slope2Low {A B D:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (thin:¬(X∣B∧X∣h.eval (C x))):
  ∃T:L[X],T.eval 0=x∧¬X^3∣h.eval T:=by
 by_cases bad:X^3∣h.eval (C x)
 case neg=>exact ⟨C x,eval_C,bad⟩
 refine ⟨C x+X,by simp,fun dv=>thin ⟨?_,dvd_trans (dvd_pow_self _ (by decide)) bad⟩⟩
 rw [walk51 src] at dv
 have q:(X:L[X])^3∣B*X^2:=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide:3≤4)) A)).mp ((dvd_add_right bad).mp dv)
 rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one] at q
 exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q
variable [Nonempty I] [Infinite L]

private theorem alt54 {A B D T:L[X]} {n:ℕ}
  (src:h=C A*X^4+C B*X^2+C D)
  (le:n≤3) (thin:¬X^n∣B):
  ∃R:L[X],X^2∣R-T∧¬X^(n+4)∣h.eval R:=by
 by_cases yes:X^(n+4)∣h.eval T
 case neg=>exact ⟨T,by rw [sub_self];exact dvd_zero _,yes⟩
 refine ⟨T+X^2,by rw [add_sub_cancel_left],fun d=>thin ?_⟩
 rw [walk51 src,←pow_mul,←pow_mul] at d
 have b:X^(n+4)∣B*X^(2*2):=
  (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:n+4≤2*4)) A)).mp
   ((dvd_add_right yes).mp d)
 rw [pow_add] at b
 exact (mul_dvd_mul_iff_right (pow_ne_zero 4 X_ne_zero)).mp b
private theorem near54 {A B D T:L[X]} (src:h=C A*X^4+C B*X^2+C D)
  (h3:¬(X^2∣B∧X^4∣h.eval (C x))) (tx:T.eval 0=x):
  ∃R:L[X],X^2∣R-T∧¬X^6∣h.eval R:=by
 by_cases y:X^2∣B
 case neg=>exact alt54 src (by decide) y
 refine ⟨T,by rw [sub_self];exact dvd_zero _,fun d=>h3 ⟨y,?_⟩⟩
 have t:X∣T-C x:=by rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,tx,eval_C,sub_self]
 have c:=walk51 src (C x) (T-C x)
 rw [add_sub_cancel] at c
 have u: X^4∣h.eval T:=(pow_dvd_pow _ (by decide:4≤6)).trans d
 rw [c] at u
 apply (dvd_add_left (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd t 4) A) ?_)).mp u
 rw [show (4:ℕ)=2+2 from rfl,pow_add]
 exact mul_dvd_mul y (pow_dvd_pow_of_dvd t 2)
private theorem lift54 {w n:ℕ}
  (hd:h.natDegree=4) (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0) (sh:shared53 P Q p)
  (up:∀T:L[X],T.eval 0=x→∃R:L[X],X^2∣R-T∧¬X^(n+1)∣h.eval R):
  Route54 h 4 P Q p w ((n:ℝ)/2):=by
 refine .inr ⟨by positivity,?_⟩
 intro i hi
 have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp [hit,ne] at hi
 have nz:(Q i).eval 0≠0:=by
  rcases pq i with o|o
  ·exact right_ne_zero_of_mul (e ▸ o)
  exact o
 have cop:IsCoprime (Q i) (X^2):=by
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  exact irreducible_X.coprime_iff_not_dvd.mpr (by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact nz)
 obtain ⟨a,b,eq⟩:=cop
 let T:=a*P i
 have t:X^2∣T*Q i-P i:=⟨-b*P i,by
  unfold T
  linear_combination P i*eq⟩
 have tx:T.eval 0=x:=by
  have d:X∣T*Q i-P i:=(dvd_pow_self _ (by decide:2≠0)).trans t
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,sub_eq_zero,e] at d
  exact mul_right_cancel₀ nz d
 obtain ⟨R,rt,no⟩:=up T tx
 have hn:h.eval R≠0:=by intro hz;exact no (hz ▸ dvd_zero _)
 have hc:(h.eval R).rootMultiplicity 0≤ n:=by
  by_contra! h
  apply no
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp h
 refine ⟨R,by rwa [form_one _ _ _ hd.le],?_,?_⟩
 ·rw [form_one _ _ _ hd.le]
  linarith only [show ((h.eval R).rootMultiplicity 0:ℝ)≤n by exact_mod_cast hc]
 intro j hj
 apply (IsCoprime.symm (show IsCoprime (Q i) (X^2) from ⟨a,b,eq⟩)).dvd_of_dvd_mul_left
 rw [show Q i*(R*Q j-P j)=(R-T)*(Q i*Q j)+(T*Q i-P i)*Q j+(P i*Q j-Q i*P j) by ring]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_left rt _) (dvd_mul_of_dvd_left t _)) (sh i j hi hj)
theorem lowTariff {u:ℕ} (v:Bench h B e P Q a p x g)
  (hz:z=369/50) (fac:h=C (X^d₀)*H)
  (r:Repair H B e P Q (shade a d₀) p w (2*g) c u) (hc:c≤2)
  (gc:c=0→g≤1) (hw:u=0∧w=2):
  lowScope h B e P Q a p g z≤lowCharge z +165/4*d₀:=by
 obtain ⟨_,eq,rc⟩:=v.toWall.reduce fac
 have cap (i:I):3*shade a d₀ i+2*g+c*p i≤capW a p g 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  have:=eq i
  omega
 have pm (i:I):p i≤capW a p g 0 i:=by unfold capW capV;omega
 have m:=r.tariff cap pm (z*1413/2000-3) (z/Fintype.card I)
  (by subst z<;>linarith only [show (c:ℝ)≤2 by exact_mod_cast hc])
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
 push_cast at m
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d₀ i:ℝ)+(d₀:ℝ)):=by
  exact Finset.sum_congr rfl fun i _=>by exact_mod_cast eq i
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 have pay:lowScope h B e P Q a p g z≤
   3*(z*1413/2000-3)^2+(6*(z*1413/2000-3)-(c:ℝ))*w+
   (2-2*(c:ℝ))/3*g+(6*z-(e:ℝ))*d₀+4*u:=by
  unfold lowScope
  simp only [ss,rc,Nat.cast_add,Nat.cast_mul]
  have n':=div_mul_cancel₀ z n
  linarith only [m,congrArg (fun t:ℝ=>t*d₀) n',congrArg (fun t:ℝ=>t*g) n']
 have he:(13:ℝ)≤e:=by exact_mod_cast v.room
 have hd:=mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d₀)
 refine pay.trans ?_
 have hg:(2-2*(c:ℝ))/3*g≤2/3:=by
  rcases Nat.eq_zero_or_pos c with zc|pc
  ·rw [zc];norm_num;exact gc zc
  exact (mul_nonpos_of_nonpos_of_nonneg
   (by linarith only [show (1:ℝ)≤c by exact_mod_cast pc]) (Nat.cast_nonneg g)).trans (by norm_num)
 subst z
 rcases hw with ⟨rfl,rfl⟩
 norm_num [lowCharge] at hg ⊢
 linarith only [hd,hg,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) d₀]
theorem lowDeep53 {u:ℕ} (v:Bench h B e P Q a p x g)
  (hz:z=369/50) (fac:h=C (X^d₀)*H)
  (r:Repair H B e P Q (shade a d₀) p w (2*g) c u) (hc:c≤2)
  (gc:c=0→g≤1) (sh:shared53 P Q p) {W cost:ℝ}
  (route:Route54 H 4 P Q p w W)
  (num:3*(z*1413/2000-3)^2/2+(6*(z*1413/2000-3)-(c:ℝ))*W+
    2/3+(6*z-13)*d₀+4*u≤lowCharge z+165/4*d₀+cost):
  lowScope h B e P Q a p g z≤lowCharge z+165/4*d₀+cost:=by
 obtain ⟨_,eq,rc⟩:=v.toWall.reduce fac
 have cap (i:I):3*shade a d₀ i+2*g+c*p i≤capW a p g 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  have:=eq i
  omega
 have pm (i:I):2*p i≤capW a p g 0 i:=by unfold capW capV;omega
 have m:=r.tariff54 cap pm sh.fan (.inl rfl) route (z*1413/2000-3) (z/Fintype.card I)
  (by subst z<;>linarith only [show (c:ℝ)≤2 by exact_mod_cast hc])
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
 push_cast at m
 norm_num only [Nat.cast_one,one_add_one_eq_two] at m
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d₀ i:ℝ)+(d₀:ℝ)):=by
  exact Finset.sum_congr rfl fun i _=>by exact_mod_cast eq i
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 have pay:lowScope h B e P Q a p g z≤
   3*(z*1413/2000-3)^2/2+(6*(z*1413/2000-3)-(c:ℝ))*W+
   (2-2*(c:ℝ))/3*g+(6*z-(e:ℝ))*d₀+4*u:=by
  unfold lowScope
  simp only [ss,rc,Nat.cast_add,Nat.cast_mul]
  have n':=div_mul_cancel₀ z n
  linarith only [m,congrArg (fun t:ℝ=>t*d₀) n',congrArg (fun t:ℝ=>t*g) n']
 have he:(13:ℝ)≤e:=by exact_mod_cast v.room
 have hd:=mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d₀)
 refine pay.trans ?_
 have hg:(2-2*(c:ℝ))/3*g≤2/3:=by
  rcases Nat.eq_zero_or_pos c with zc|pc
  ·rw [zc];norm_num;exact gc zc
  exact (mul_nonpos_of_nonpos_of_nonneg
   (by linarith only [show (1:ℝ)≤c by exact_mod_cast pc]) (Nat.cast_nonneg g)).trans (by norm_num)
 linarith only [num,hg,hd]
include N in
theorem Bench.lowQuote (v:Bench h B e P Q a p x g)
  (hz:z=369/50)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (ex:¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 3∨¬B6407Prefix.OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  lowScope h B e P Q a p g z≤lowCharge z+165/4*d₀ +
   (if d₀=0∧X^2∣A₂∧X^4∣h.eval (C x) then (if X^3∣A₂ then 18 else 55/4) else 0):=by
 obtain ⟨v',eq,_⟩:=v.toWall.reduce fac
 let u:Bench H B e P Q (shade a d₀) p x g:=⟨v',v.room,v.hit,v.prim,
  fun i=>(pow_dvd_pow _ (by have:=eq i; omega:3*shade a d₀ i+2*g≤3*a i+2*g)).trans (v.raw i)⟩
 have fix (hg:2≤g):PatchFee H B e P Q (shade a d₀) x (2*g) 1 0:=by
  simp only [PatchFee,pow_zero,map_one,one_mul]
  by_cases hd:d₀=0
  ·have same:h=H:=by simpa only [hd,pow_zero,map_one,one_mul] using fac
   have kh(i:I):X^(shade a d₀ i)∣form H 4 (P i) (Q i):=by
    rw [v'.eq];simpa using pow_rootMultiplicity_dvd (form H 4 (P i) (Q i)) (0:L)
   rw [same] at slo recov
   exact thickFix N x P Q (shade a d₀) v'.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov (by omega) rk kh
  refine ⟨0,fun _=>dvd_zero _,by simpa using v.bd,?_⟩
  intro i _
  simp only [mul_zero,add_zero]
  exact (pow_dvd_pow _ (by have:=eq i;omega:3*shade a d₀ i+2*g+1≤3*a i+2*g)).trans (v.raw i)
 have unique:=forced53 N src ex fe v.pq ye slo v.hit
 have pay2 (tr:Trial H 4 P Q p 2):
   lowScope h B e P Q a p g z≤lowCharge z+165/4*d₀:=by
  let c:=if g≤1 then 0 else 1
  have r':Repair H B e P Q (shade a d₀) p 2 (2*g) c 0:=by
   refine u.repair (fun _=>pr) tr (fun _=>rfl) ?_
   unfold c
   split
   ·intro t;omega
   ·intro _;exact fix (by omega)
  simpa using lowTariff v hz fac r' (by unfold c;split<;>omega) (by unfold c;split<;>omega) ⟨rfl,rfl⟩
 by_cases ht:d₀=0∧¬(X^2∣A₂∧X^4∣h.eval (C x))
 ·have same:h=H:=by simpa only [ht.1,pow_zero,map_one,one_mul] using fac
  by_cases reg:X∣A₂∧X∣h.eval (C x)
  ·by_cases cc:X^3∣h.eval (C x)
   case neg=>
    have sp:∃T:L[X],T.eval 0=x∧¬X^3∣H.eval T:=⟨C x,eval_C,by rw [←same];exact cc⟩
    exact (pay2 (makeTrial v'.hd v.hit sp)).trans (by simp [ht.1,ht.2])
   have sp:=slope3 (x:=x) src (fun a b=>ht.2 ⟨a,b⟩)
   have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
    rw [v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
   let t:ℕ:=if 2*g=0 then 1 else 0
   have fee:PatchFee h B e P Q a x (2*g) (t+1) t:=
    regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
     y ye slo recov src reg.1 reg.2 (fun a b=>ht.2 ⟨a,b⟩) rk kh (by omega)
   have td:t≤1:=by unfold t;split<;>decide
   have rr:Repair h B e P Q (shade a 0) p 3 (2*g) (t+1) t:=by
    rw [show shade a 0=a by ext;simp [shade]]
    exact v.repair (fun _=>same.symm ▸ pr) (makeTrial v.hd v.hit sp)
     (fun _=>by unfold t;split<;>omega) (fun _=>fee)
   have sh:=unique reg.1 cc
   have route:Route54 h 4 P Q p 3 (5/2):=by
    simpa using lift54 (w:=3) (n:=5) v.hd v.pq v.hit sh (fun T e=>near54 src ht.2 e)
   have price:=lowDeep53 v hz (show h=C (X^0)*h by simp) rr (by omega)
    (by omega) sh (cost:=0) route (by
     rcases show t=0∨t=1 by omega with h|h<;>rw [h,hz]<;>norm_num [lowCharge])
   simpa [ht.1,ht.2] using price
  have sp:=slope2Low src reg
  rw [same] at sp
  refine (pay2 (makeTrial v'.hd v.hit sp)).trans ?_
  simp [ht.1,ht.2]
 have tr:=makeTrial v'.hd v.hit (slope4 (split51 src fac) pr x)
 by_cases hd:d₀=0
 ·have m:X^2∣A₂∧X^4∣h.eval (C x):=by tauto
  let c:=if g≤1 then 0 else 1
  have r':Repair H B e P Q (shade a d₀) p 4 (2*g) c 0:=by
   refine u.repair (fun _=>pr) tr (fun _=>rfl) ?_
   unfold c
   split
   ·intro t;omega
   ·intro _;exact fix (by omega)
  have sh:=unique (dvd_trans (dvd_pow_self _ (by decide:2≠0)) m.1) (dvd_trans (pow_dvd_pow _ (by decide:3≤4)) m.2)
  have hc:c≤2:=by unfold c;split<;>omega
  have gc:c=0→g≤1:=by unfold c;split<;>omega
  by_cases b:X^3∣A₂
  ·have price:=lowDeep53 v hz fac r' hc gc sh (W:=4) (cost:=18) (.inl (by norm_num)) (by
    rw [hd,hz]
    unfold c
    split<;>norm_num [lowCharge])
   simpa [hd,m,b] using price
  have same:h=H:=by simpa only [hd,pow_zero,map_one,one_mul] using fac
  have route:Route54 H 4 P Q p 4 (6/2):=by
   rw [←same]
   simpa using lift54 (w:=4) (n:=6) v.hd v.pq v.hit sh (fun T _=>alt54 (T:=T) src (by decide:3≤3) b)
  have price:=lowDeep53 v hz fac r' hc gc sh (cost:=55/4) route (by
   rw [hd,hz]
   unfold c
   split<;>norm_num [lowCharge])
  simpa [hd,m,b] using price
 by_cases cc:X^3∣h.eval (C x)
 case neg=>
  have no:¬X^3∣H.eval (C x):=by
   intro k
   apply cc
   rw [fac,eval_mul];exact dvd_mul_of_dvd_right k _
  simpa [hd] using pay2 (makeTrial v'.hd v.hit ⟨C x,eval_C,no⟩)
 have bb:X∣A₂:=by
  have h2:h.coeff 2=A₂:=by rw [src];simp [coeff_C_mul,coeff_X_pow]
  rw [←h2,fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hd) _
 have r':Repair H B e P Q (shade a d₀) p 4 (2*g) 2 0:=by
  refine u.repair (fun _=>pr) tr (fun _=>rfl) ?_
  intro _
  simp only [PatchFee,pow_zero,map_one,one_mul]
  refine ⟨0,fun _=>dvd_zero _,by simpa using v.bd,?_⟩
  intro i _
  simp only [mul_zero,add_zero]
  exact (pow_dvd_pow _ (by have:=eq i;omega:3*shade a d₀ i+2*g+2≤3*a i+2*g)).trans (v.raw i)
 have de:(1:ℝ)≤d₀:=by exact_mod_cast (show 1≤d₀ by omega)
 have price:=lowDeep53 v hz fac r' le_rfl (by omega) (unique bb cc)
  (W:=4) (cost:=0) (.inl (by norm_num)) (by
   rw [hz]
   norm_num [lowCharge]
   linarith only [de])
 simpa [hd] using price
