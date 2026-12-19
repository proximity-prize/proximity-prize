import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
import ProximityPrize.SubmissionBinaryLower.DarbouxSlope53
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove B6401KerDOrders B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
theorem ordinary53 {g:BiPoly L} {x:L} {y:E}
  (hi:high 1 (y+φ (C x))) (ord:OrdinaryOrder (g.comp (C (C x)+X)) 3):
  high 3 (V(y) g):=by
 rw [←CharTwo.sub_eq_add] at hi
 apply high.chartOrder (P:=C x) (k:=1) _ hi
 have b:=blow_divisible _ _ ord
 change C (X:L[X])^3∣(g.comp (C (C x)+X)).comp (C X*X) at b
 rw [comp_assoc,add_comp,C_comp,X_comp,←map_pow] at b
 rw [order,chartApply,pow_one]
 exact b
theorem van53 {g:BiPoly L} {y:E} (hi:high 1 y) (ord:OrdinaryOrder g 3):
  high 3 (V(y) g):=by
 apply ordinary53 (x:=0)
 ·simpa using hi
 simpa using ord
theorem base53 (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X∣b) (cc:X^3∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 3:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw [src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw [hh]
 have b0:=X_dvd_iff.mp bb
 intro i j hj
 have hju:j≤2:=by omega
 interval_cases j<;>simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·have:i=0:=by omega
  rw [this];exact b0
theorem deduct53 {g:BiPoly L} {x:L} {y:E} (hi:high 1 (y+φ (C x)))
  (low:X^2∣(g.comp (C (C x)+X)).coeff 1)
  (hp:high 3 (V(y) g)):
  let F:=g.comp (C (C x)+X)
  high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y+φ (C x))^2):=by
 intro F
 let R:=F+(C (F.coeff 0)+C (F.coeff 2)*X^2)
 have o:OrdinaryOrder R 3:=by
  intro i j ij
  unfold R
  have hju:j≤2:=by omega
  interval_cases j<;>simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] <;>
   norm_num [CharTwo.add_self_eq_zero]
  exact X_pow_dvd_iff.mp low i (by omega)
 have yv:V(y+φ (C x)) F=V(y) g:=by
  unfold F
  simp only [coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
  rw [add_comm y,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have c:=hp.add (van53 hi o)
 unfold R at c
 rw [map_add,yv,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at c
 simpa only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X] using c
theorem twice53 {p:L[X]} (u:X^3∣p^2):X^2∣p:=by
 by_cases pn:p=0
 ·simp [pn]
 have h:3≤(p*p).rootMultiplicity 0:=by
  rw [le_rootMultiplicity_iff (mul_ne_zero pn pn),C_0,sub_zero,←pow_two]
  exact u
 rw [rootMultiplicity_mul (mul_ne_zero pn pn)] at h
 simpa using (le_rootMultiplicity_iff (a:=0) pn).mp (show 2≤p.rootMultiplicity 0 by omega)
theorem lead53 (F:BiPoly L) (u:E) (yi:high 1 u)
  (li:high 3 (φ (F.coeff 0)+φ (F.coeff 2)*u^2))
  (fc:X^2∣F.coeff 1) (bad:¬OrdinaryOrder F 3):
  (F.coeff 2).eval 0≠0:=by
 intro z
 have dvd:X^1∣F.coeff 2:=by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,z]
 have y2:=yi.pow 2
 rw [one_mul] at y2
 have h1:high 1 (φ (F.coeff 2)):=hpoly (i:=1) (P:=F.coeff 2) dvd
 have hu:=h1.mul y2
 rw [show (1:ℕ)+2=3 from rfl] at hu
 have d₀:=li.add hu
 rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at d₀
 have f0:=unpoly (P:=F.coeff 0) (i:=3) d₀
 apply bad
 intro m v uv
 have hvu:v≤2:=by omega
 interval_cases v
 ·exact X_pow_dvd_iff.mp f0 _ (by omega)
 ·exact X_pow_dvd_iff.mp fc _ (by omega)
 ·exact X_pow_dvd_iff.mp dvd _ (by omega)
theorem sum53 {u v q:E} {P Q A B a b:L[X]}
  (ye:φ Q*u=φ P) (yf:φ B*v=φ A)
  (li:high 3 (φ a+φ b*(u+q)^2)) (lj:high 3 (φ a+φ b*(v+q)^2))
  (nz:b.eval 0≠0):X^2∣P*B-Q*A:=by
 have sq:high 3 ((u+v)^2):=by
  apply divreg nz
  have w:=li.add lj
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←mul_add,
    ←add_pow_char _ _ 2,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at w
  exact w
 apply twice53
 apply unpoly
 rw [CharTwo.sub_eq_add,map_pow,map_add,map_mul,map_mul,←ye,←yf,
  show φ Q*u*φ B+φ Q*(φ B*v)=φ (Q*B)*(u+v) by rw [map_mul];ring,mul_pow]
 have hb:=((high.basic (Q*B)).pow 2).mul sq
 rw [zero_mul,zero_add] at hb
 exact hb
include N in
theorem forced53 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E} {h f:BiPoly L} {x:L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c)
  (exactm:¬OrdinaryOrder (f.comp (C (C x)+X)) 3∨¬OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (bb:X∣b) (cc:X^3∣h.eval (C x)):
  shared53 P Q p:=by
 have ho:=base53 x src bb cc
 let F:=f.comp (C (C x)+X)
 have fc:X^2∣F.coeff 1:=by
  unfold F
  rw [fe,X_pow_dvd_iff]
  intro i hi
  rw [coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have pay (i:I) (hi:p i=1):high 1 (y i+φ (C x)) ∧
   high 3 (φ (F.coeff 0)+φ (F.coeff 2)*(y i+φ (C x))^2):=by
  rw [hit] at hi
  split at hi
  case isFalse=>omega
  rename_i e
  obtain ⟨yr,ys⟩:=finiteHit (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (pq i) e (ye i)
  refine ⟨ys,deduct53 (g:=f) (y:=y i) (x:=x) ys fc ?_⟩
  rw [slo]
  apply high.mul (i:=3) (j:=0)
  ·exact ordinary53 (g:=h) (y:=y i) (x:=x) ys ho
  exact (regular12 N yr).1
 intro i j hi hj
 obtain ⟨yi,li⟩:=pay i hi
 obtain ⟨_,lj⟩:=pay j hj
 have nz:=lead53 F _ yi li fc (exactm.resolve_right (fun e=> e ho))
 exact sum53 (q:=φ (C x)) (a:=F.coeff 0) (b:=F.coeff 2) (ye i) (ye j) li lj nz
set_option maxHeartbeats 410000
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem fanTerm54
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  ∃G:BiPoly L,G.natDegree≤5∧¬X^5∣G.coeff 5 ∧
    ∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw [src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring

 have hc:H.coeff 4=a:=by rw [hh];simp [coeff_C_mul,coeff_X_pow,coeff_C]
 have an:a.eval 0≠0:=by
  intro z
  have bv:b.eval 0=0:=by
   rw [←coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp bb _ (by decide)
  have cv:(h.eval (C x)).eval 0=0:=by
   rw [←coeff_zero_eq_eval_zero];exact X_pow_dvd_iff.mp cc _ (by decide)
  simp [src,z,bv] at cv
  exact pr (by simp [src,z,bv,cv])
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree≤g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree≤_
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw [natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_⟩
 ·rw [natDegree_X];have h':(blow H).natDegree≤4:=(deg h).trans hd
  omega
 ·rw [coeff_add,show (5:ℕ)=4+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have v:(X:L[X])^4*X∣X^4*a:=by
   rw [←pow_succ]
   exact (dvd_add_right (dvd_mul_right _ _)).mp z
  have d:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp v
  exact an (by rw [←coeff_zero_eq_eval_zero];exact X_dvd_iff.mp d)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only [eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←e,coe_eval₂RingHom]
private theorem fanRoot54 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<5) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^5∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw [map_mul,frmRat T 5 td (by intro z;apply qn;rw [z,eval_zero]) ve,je,map_mul]
   rw [show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw [eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw [←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw [X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))

private theorem base54 (x:L) {h:BiPoly L} {a b c:L[X]}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x)):
  OrdinaryOrder (h.comp (C (C x)+X)) 4:=by
 have hh:h.comp (C (C x)+X)=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  rw [src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 rw [hh]
 intro i j hj
 have hju:j≤3:=by omega
 interval_cases j<;>simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]<;>norm_num
 ·exact X_pow_dvd_iff.mp cc i hj
 ·exact X_pow_dvd_iff.mp bb _ (by omega)
include N in
private theorem fanHigh54 {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 5 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 4 (V(y) h):=by
  have hi:=high.mul hX hv
  rw [Nat.add_zero,←show y-φ (C x)=φ X*v by rw [yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have r:=blow_divisible _ _ (base54 x src bb cc)
  change C (X:L[X])^4∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw [comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw [order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw [yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw [slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(regular12 N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (4:ℕ)+1=5 from rfl] at ra
 exact ra
include N in
theorem slopeFan54 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (bb:X^2∣b) (cc:X^4∣h.eval (C x))
  (pr:h.map (evalRingHom 0)≠0) (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  fan54 P Q p 5:=by
 obtain ⟨G,gd,gg,ge⟩:=fanTerm54 src bb cc pr fd hd
 have gn:G≠0:=fun z=>gg (by rw [z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw [fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<5:=by
  by_contra! bad
  apply gg
  rw [fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp [hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw [←eq];ring⟩⟩
 choose R de using dec
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans td)),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw [z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw [ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw [ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply fanRoot54 tn td fac jl qn ve
  rw [ge v _ yv]
  exact fanHigh54 N src bb cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw [e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
