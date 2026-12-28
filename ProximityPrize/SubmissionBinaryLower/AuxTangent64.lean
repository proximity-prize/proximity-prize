import ProximityPrize.SubmissionBinaryLower.FlexFan60
set_option linter.all false
set_option Elab.async false
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove ucn ucD
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
theorem uAeN
  (src:h=C a*X^4+C b*X^2+C c)
  (cc:X^2∣h.eval (C x)) (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  ∃G:BiPoly L,G.natDegree≤5∧(∃k,¬X^3∣G.coeff k) ∧
    (∀i:ℕ,3< i→X^3∣G.coeff i)∧
    G=(f.comp (C (C x)+X)).comp (C X*X)+X*(h.comp (C (C x)+X)).comp (C X*X)∧∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree≤g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree≤_
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_,rfl,?_⟩
 ·rw[natDegree_X];have h':(blow H).natDegree≤4:=(deg h).trans hd
  omega
 ·by_cases bb:X∣b
  ·refine ⟨1,?_⟩
   have hc:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have hef:F.coeff 1=(H.coeff 0).derivative:=fe
   rw[coeff_add,show (1:ℕ)=0+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hef,hc,
    pow_zero,pow_one,one_mul]
   intro z
   apply small
   refine ⟨bb,?_⟩
   rw[X_pow_dvd_iff]
   intro k hk
   have a:=X_pow_dvd_iff.mp z k hk
   interval_cases k
   ·simpa using a
   ·exact X_pow_dvd_iff.mp cc _ (by decide)
   ·simpa [coeff_X_mul,coeff_derivative,CharTwo.add_self_eq_zero] using a
  refine ⟨3,?_⟩
  have hc:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
  rw[coeff_add,show (3:ℕ)=2+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have d:=(dvd_add_right (dvd_mul_right _ _)).mp z
  rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d
  exact bb d
 ·intro i hi
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw[coeff_add,coeff_X_mul,blow_coeff,blow_coeff]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←e,coe_eval₂RingHom]
theorem uAE8 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<3) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 3 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^3∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
include N in
theorem uAeM {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 3 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 2 (V(y) h):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (h.comp (C (C x)+X)) 2:=by
   rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
   intro i j ij
   have jl:j≤1:=by omega
   interval_cases j<;>simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have e:=X_pow_dvd_iff.mp cc i (by omega)
   simpa [src,coeff_zero_eq_eval_zero] using e
   have cp (n:ℕ):((C (C x):BiPoly L)^n).coeff 1=0:=by rw[←map_pow,coeff_C];rfl
   rw[cp,cp];simp
  have r:=upL _ _ hb
  change C (X:L[X])^2∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(usU N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (2:ℕ)+1=3 from rfl] at ra
 exact ra
theorem uAs0 {L:Type} [Field L] {p:L[X]} (nz:p≠0)
  (deg:p.natDegree≤3) (v:L) (hv:v∈p.roots.toFinset) (dz:p.derivative.eval v=0):
  p.roots.toFinset.card≤2:=by
 have vr:IsRoot p v:=(mem_roots nz).mp (Multiset.mem_toFinset.mp hv)
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr vr
 have qn:q≠0:=by intro e;apply nz;rw[hq,e,mul_zero]
 have qv:q.eval v=0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C] at dz
  simpa using dz
 have sub:p.roots.toFinset⊆q.roots.toFinset:=by
  intro z zh
  have ze:=((mem_roots nz).mp (Multiset.mem_toFinset.mp zh))
  change p.eval z=0 at ze
  rw[hq,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ze
  exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (ze.elim (fun t=>t.symm ▸ qv) id))
 have qd:q.natDegree≤2:=by
  rw[hq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at deg
  omega
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans qd))

theorem uAtC {v y:E}
 (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (yv:y=φ (C x)+φ X*v) (hv:high 0 v)
 (he:high 3 (V(y) h)):
 high 3 (V(v) (derivative ((f.comp (C (C x)+X)).comp (C X*X)+
    X*(h.comp (C (C x)+X)).comp (C X*X)))):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have hy:h.derivative=0:=by
  rw[src,derivative_add,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  have dy(p:BiPoly L):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm p,CharTwo.add_self_eq_zero]
  simp only[dy,mul_zero,zero_mul,add_zero]
 have fh:high 2 (V(y) f.derivative):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (f.derivative.comp (C (C x)+X)) 2:=by
   have co:(h.comp (C (C x)+X)).coeff 0=h.eval (C x):=by
    rw[coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
   have eq:derivative (f.comp (C (C x)+X))=f.derivative.comp (C (C x)+X):=by
    rw[derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul]
   rw[←eq]
   intro i j ij
   rcases show j=0∨j=1 by omega with rfl|rfl
   ·rw[coeff_derivative,show (0:ℕ)+1=1 by decide,fe,co]
    norm_num
    rw[coeff_derivative]
    rcases show i=0∨i=1 by omega with rfl|rfl
    ·rw[X_pow_dvd_iff.mp cc 1 (by decide),zero_mul]
    ·norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
   ·rw[coeff_derivative]
    norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
  have r:=upL _ _ hb
  change C (X:L[X])^2∣(f.derivative.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have hs:high 3 (φ X*V(y) f.derivative+V(y) h):=(hX.mul fh).add he
 simpa only [derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,hy,
   zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,comp_zero,coe_eval₂RingHom,
   eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,mul_one,eval₂_comp,yv] using hs

include N in
theorem uDa1 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h)):
  fan54 P Q p 2:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=uAeN src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 have root (i:I) (ip:p i=1):
   (R i).eval 0/(Q i).eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply uAE8 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact uAeM N src cc yv hv (slo i)
 obtain ⟨i,ip,he⟩:=tall
 have der:(derivative (T.map (evalRingHom 0))).eval ((R i).eval 0/(Q i).eval 0)=0:=by
  rw[derivative_map]
  by_cases nz:T.derivative.map (evalRingHom 0)=0
  ·rw[nz,eval_zero]
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  have jt:T.derivative.natDegree≤5:=(natDegree_derivative_le T).trans (by omega)
  have je:G.derivative=C (X^j)*T.derivative:=by
   rw[fac,derivative_mul,derivative_C,zero_mul,zero_add]
  have hg:high 3 (V(v) G.derivative):=by
   rw[ge.2.1]
   exact uAtC src cc fe yv hv he
  exact (mem_roots nz).mp (Multiset.mem_toFinset.mp (uAE8 nz jt je jl qn ve hg))
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,uAs0 tn deg _ (root i ip) der,
   fun i=>(R i).eval 0/(Q i).eval 0,root,?_⟩
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
include N in
theorem uDa0 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  fan54 P Q p 3:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=uAeN src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans deg),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply uAE8 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact uAeM N src cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
def uiI (e:ℕ):ℝ:=if e=13 then 142/5 else if e=14 then 135/2 else 70
def unT (e:ℕ):ℝ:=if e=13 then 137/5 else if e=14 then 135/2 else 69
theorem uCV9 {e g:ℕ} {S D R T H U:ℝ}
 (hg:0<g) (he:13≤e) (hi:e≤15) (rn:0≤R) (hn:0≤H) (hr:H≤R) (tn:0≤T)
 (ut:U≤T) (dn:0≤D) (vol:3*R+2*(g:ℝ)*T≤e)
 {W ρ F:ℝ} (hw:H≤W) (hu:U≤ρ) (fn:0≤F)
 (kind:(W=1∧ρ=1)∨(W=2∧ρ=5/6))
 (bd:∀l:ℝ,S≤3*(ue3 e)^2*ρ+6*ue3 e*H+uhc e*g-
     (2*(g:ℝ)+D)*R+6*l*(R-ueJ e+ue3 e*U)+3*l^2*T):
 S≤unT e+F:=by
 have gn:0≤(g:ℝ):=by positivity
 have dr:=mul_nonneg dn rn
 have ut':=mul_le_mul_of_nonneg_left ut gn
 have gu:=mul_le_mul_of_nonneg_left hu gn
 have gr:=mul_le_mul_of_nonneg_left hr gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 have gl:(1:ℝ)≤g:=by exact_mod_cast hg
 by_cases large:6≤g
 ·have gg:(6:ℝ)≤g:=by exact_mod_cast large
  have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
  have r:=bd (2/3*g)
  have rr:=mul_nonneg gn rn
  interval_cases e
  all_goals norm_num[unT,uhc,ueJ,ue3] at r vol gv ⊢;linarith only[gg,r,ru,rr,rn,ut',vol,hr,dr,gv,fn]
 have gh:(g:ℝ)≤5:=by exact_mod_cast (by omega:g≤5)
 have box:=mul_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr hw)
 have floor:=mul_nonneg (sub_nonneg.mpr gl) hn
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·interval_cases e
  ·have r:=bd (887/1000*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (847/1000*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (97/125*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (24/25*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (259/250*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (233/250*g)
   norm_num[unT,uhc,ueJ,ue3] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]

end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
section
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
variable {h H B f:L[X][X]} {e g d w:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
def uqx (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=ueJ e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)+uhc e*g-
 ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 0) i j)
theorem uCV4 (e:ℕ) (u:13≤e) (v:e≤15):
 6*ueJ e-(e:ℝ)-(if e=13 then (10:ℝ) else if e=14 then 19 else 123/10)≤(if e=13 then (19:ℝ) else if e=14 then 102/5 else 27):=by
 interval_cases e<;>norm_num[ueJ]
private theorem uAzs {S R T A U ρ F:ℝ} (he:13≤e) (hi:e≤15) (hd:0<d) (rn:0≤R)
 (nn:0≤F) (ar:A≤R) (aw:A≤w) (ut:U≤T) (uo:U≤ρ)
 (kind:(w=1∧ρ=1)∨(w=4∧ρ=1/2)) (atZero:g=0→A≤2)
 (vol:3*R+(2*(g:ℝ)+3*d)*T≤(if g=0 then (15:ℝ) else e))
 (bd:∀l:ℝ,S≤3*(ue3 e)^2*ρ+6*ue3 e*A+uhc e*g-
     (2*(g:ℝ)+3*d)*R+6*l*(R-ueJ e+ue3 e*U)+3*l^2*T):
 S+(if e=13 then (10:ℝ) else if e=14 then 19 else 123/10)*d≤unT e+F:=by
 have ev:(if g=0 then (15:ℝ) else e)≤15:=by split<;>norm_cast<;>omega
 have vn:0≤2*(g:ℝ)+3*d:=by positivity
 have box:=vol.trans ev
 have bx:=mul_le_mul_of_nonneg_left box vn
 have vu:=mul_le_mul_of_nonneg_left ut vn
 have vp:=mul_le_mul_of_nonneg_left uo vn
 have gd:(1:ℝ)≤d:=by exact_mod_cast hd
 have gn:0≤(g:ℝ):=by positivity
 have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩<;>norm_num
 have b:=bd ((2*(g:ℝ)+3*d)/3)
 by_cases large:4≤g
 ·have h:(4:ℝ)≤g:=by exact_mod_cast large
  rw[if_neg (by omega:¬g=0)] at vol
  have bx:=mul_le_mul_of_nonneg_left vol vn
  have box:=vol
  interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at b bx box ⊢<;>
    linarith only[b,ar,bx,box,vu,ru,nn,h,gd]
 have gh:(g:ℝ)≤3:=by exact_mod_cast (by omega:g≤3)
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at b vp aw ⊢<;>
    linarith only[b,aw,bx,vp,nn,gh,gd,gn]
 by_cases zero:g=0
 ·have eq:(g:ℝ)=0:=by rw[zero,Nat.cast_zero]
  have marked:=atZero zero
  have r:=bd ((if e=13 then (2:ℝ)/3 else 7/10)*(2*(g:ℝ)+3*d))
  have floor:=mul_le_mul_of_nonneg_right (show 3≤2*(g:ℝ)+3*d by linarith only[gn,gd]) rn
  interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at r vp aw ⊢<;>
    linarith only[r,ar,marked,bx,vp,nn,eq,gd,floor]
 have go:(1:ℝ)≤g:=by exact_mod_cast (by omega:1≤g)
 rw[if_neg zero] at vol
 have bx:=mul_le_mul_of_nonneg_left vol vn
 have r:=bd (3/4*(2*(g:ℝ)+3*d))
 have floor:=mul_le_mul_of_nonneg_right (show 5≤2*(g:ℝ)+3*d by linarith only[go,gd]) rn
 interval_cases e<;>norm_num[unT,uhc,ueJ,ue3] at r bx vp aw ⊢<;>
   linarith only[r,ar,aw,bx,vp,nn,go,gd,gh,floor]
theorem Bench.uAGP (v:Bench h B e P Q a p x g)
  (he:e≤15) (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (tr:Trial H 4 P Q p w) (pos:0<d∨0<g)
  {ρ F:ℝ} (nn:0≤F)
  (kind:(w=1∧ρ=1)∨(w=2∧ρ=5/6∧d=0∧fan54 P Q p 5) ∨
   (w=4∧ρ=1/2∧uwB P Q p))
  (fd:f.natDegree≤5)
  (fp:0<d→f.map (evalRingHom 0)≠0)
  (fa:0<d∨w=4→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (via:w=4→Trial f 5 P Q p 2):
  uqx h B e P Q a p g≤unT e+F+(if e=13 then (19:ℝ) else if e=14 then 102/5 else 27)*d:=by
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
 have cov:uAGQ p ρ (kernel P Q M):=by
  intro η
  rcases kind with ⟨_,rfl⟩|⟨_,rfl,_,fan⟩|⟨_,rfl,sh⟩
  ·simpa using tr.covered v.pq (fun i=>show p i≤M i by have:=pm i;omega) η
  ·have r:=ux5 tr v.pq pm fan (.inr (.inl rfl)) η
   norm_num at r ⊢;exact r
  all_goals
   have r:=ux5 tr v.pq pm sh.fan (.inl rfl) η
   norm_num at r ⊢;exact r
 let z:ℝ:=ueJ e/Fintype.card I
 let S:=6*z*∑i,(shade a d i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)-
   ((resultant H B 4 e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j+uhc e*g
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have zn:z*Fintype.card I=ueJ e:=div_mul_cancel₀ _ n
 have transfer (r:S+(if e=13 then (10:ℝ) else if e=14 then 19 else 123/10)*d≤unT e+F):uqx h B e P Q a p g≤
    unT e+F+(if e=13 then (19:ℝ) else if e=14 then 102/5 else 27)*d:=by
  have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
   apply Finset.sum_congr rfl
   intro i _
   exact_mod_cast eq i
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  unfold uqx
  simp only[ss,rc,Nat.cast_add,Nat.cast_mul]
  dsimp only[S,z,M] at r
  unfold z at zn
  linarith only[r,congrArg (fun t:ℝ=>t*d) zn,mul_le_mul_of_nonneg_right
    (uCV4 e v.room he) (Nat.cast_nonneg (α:=ℝ) d)]
 apply transfer
 have ks (i:I):shade a d i+V=shade a d i+V:=rfl
 have en:(0:ℝ)≤6*ue3 e:=by unfold ue3;split_ifs<;>norm_num
 by_cases gg:0<g
 ·obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.uAiK mp tr ks (.inr rfl)
   (le_refl V) v.bd (v.prim gg) raw (ue3 e) ρ en cov
  unfold V at vol bd
  push_cast at vol bd
  have vo:3*R+2*(g:ℝ)*T≤e:=by linarith only[vol,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) tn]
  by_cases wide:0<d
  ·refine uAzs (g:=g) v.room he wide rn nn ar aw ut uo ?_ (by intro;omega) (by rw[if_neg (by omega)];exact vol) ?_
   ·rcases kind with h|⟨_,_,h,_⟩|⟨u,r,_⟩
    ·exact .inl h
    ·omega
    exact .inr ⟨u,r⟩
   intro l
   have b:=bd z l
   rw[zn] at b
   unfold S
   linarith only[b]
  have flat:(if e=13 then (10:ℝ) else if e=14 then 19 else 123/10)*d=0:=by
   rw[show d=0 by omega]
   simp
  rw[flat,add_zero]
  have lim:∃W ρ':ℝ,A≤W∧ρ≤ρ'∧((W=1∧ρ'=1)∨(W=2∧ρ'=5/6)):=by
   rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩|⟨u,rfl,_⟩
   ·exact ⟨1,1,by simpa using aw,le_rfl,.inl ⟨rfl,rfl⟩⟩
   ·exact ⟨2,5/6,by simpa using aw,le_rfl,.inr ⟨rfl,rfl⟩⟩
   refine ⟨2,5/6,via2 ⟨f,fd,?_,via u⟩,by norm_num,.inr ⟨rfl,rfl⟩⟩
   intro i
   exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i≤a i)) (fa (.inr u) i)
  obtain ⟨W,ρ',aw',wide',case'⟩:=lim
  refine uCV9 gg v.room he rn an ar tn ut (D:=3*d) (by positivity) vo aw' (uo.trans wide') nn case' ?_
  intro l
  have b:=bd z l
  rw[zn] at b
  unfold S
  linarith only[b,mul_le_mul_of_nonneg_left wide' (show 0≤3*(ue3 e)^2 by positivity)]
 have hd:0<d:=by omega
 have pay(i:I):X^(1*shade a d i+d)∣form f 5 (P i) (Q i):=by
  apply dvd_trans _ (fa (.inl hd) i)
  exact pow_dvd_pow _ (by have:=eq i;omega)
 obtain ⟨R,T,A,U,rn,tn,an,_,ar,aw,via2,ut,uo,vol,bd⟩:=data.uAiK mp tr ks (.inl rfl)
   (show d≤V by unfold V;omega) fd (fp hd) pay (ue3 e) ρ en cov
 have g0:g=0:=by omega
 have he':=v.room
 refine uAzs (g:=g) he' he hd rn nn ar aw ut uo ?_ ?_ ?_ ?_
 ·rcases kind with h|⟨_,_,h,_⟩|⟨u,r,_⟩
  ·exact .inl h
  ·omega
  exact .inr ⟨u,r⟩
 ·intro _
  rcases kind with ⟨hw,_⟩|⟨_,_,h,_⟩|⟨u,_⟩
  ·rw[hw] at aw
   norm_num at aw
   linarith only[aw]
  ·omega
  refine via2 ⟨f,fd,?_,via u⟩
  intro i
  exact dvd_trans (pow_dvd_pow _ (by have:=eq i;omega:shade a d i≤a i)) (fa (.inl hd) i)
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
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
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
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} {z:ℝ}
theorem uDa7 {A B D:L[X]} (src:h=C A*X^4+C B*X^2+C D)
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
theorem uCV8 (r:Repair h B e P Q a p 1 0 0 0):
 uqx h B e P Q a p 0≤unT e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.tariff cap pm (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 unfold uqx unT
 by_cases he:e=13
 ·simp only[if_pos he,ue3,ueJ] at q ⊢;norm_num at q ⊢;linarith only[q]
 ·unfold ue3 ueJ at q ⊢;split_ifs at q ⊢<;>norm_num at q ⊢<;>linarith only[q]
theorem uCWG {k:ℕ} {W F:ℝ} {u:ℕ}
 (r:Repair h B e P Q a p w 0 c u) (hc:c≤2)
 (fan:fan54 P Q p k) (nk:k=1∨k=5∨k=3∨k=2)
 (route:u3j h 4 P Q p w W)
 (fee:3*(ue3 e)^2*((k:ℝ)/(k+1))+(6*ue3 e-(c:ℝ))*W+4*u≤F):
 uqx h B e P Q a p 0≤F:=by
 have cap (i:I):3*a i+0+c*p i≤capW a p 0 0 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) hc
  omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have q:=r.uBO5 cap pm fan nk route (ue3 e) (ueJ e/Fintype.card I)
  (by unfold ue3;split_ifs<;>linarith only[show (c:ℝ)≤2 by exact_mod_cast hc])
 norm_num[uqx] at q ⊢
 linarith only[q,fee]

theorem uCWC (r:Repair h B e P Q a p 2 0 0 0)
 (fan:fan54 P Q p 3) (bd:∀i,p i=1→a i≤2):
 uqx h B e P Q a p 0≤unT e:=by
 have cap (i:I):3*a i+0+0*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p 0 0 i:=by unfold capW capV;omega
 have v:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 have q:=v.uCCy pm fan bd r.trial (c:=0) (V:=0) (fun i=>by simp) (by omega)
  (ue3 e) (ueJ e/Fintype.card I) (by unfold ue3;split_ifs<;>norm_num)
 have k:3*(ue3 e)^2*(3/4)+6*ue3 e*(3/4*2)≤unT e:=by
  unfold ue3 unT;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,k]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
theorem uBPP (m:Measure L) {p:L[X]} (low:p.eval 0=0):
  richV m (ι p) 1:=by
  have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from low)
  simpa only [Nat.cast_one] using atLeast m a
theorem uAmw [Infinite L] (h:Fac m g d) (gd:g.natDegree=d)
  (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0):
  1≤∑i,min 1 (m.val (h.α i).y):=by
  have gn:g≠0:=by intro e;rw[e,Polynomial.map_zero] at pr;contradiction
  have cn:g.coeff d≠0:=by rw[←gd];exact leadingCoeff_ne_zero.mpr gn
  have k:=uBPP m low |>.val (inj0 cn)
  have n:=inj0 cn
  have eq:=h.anyValue 1 0
  simp only[form_far,coeff_map,one_mul,zero_mul,sub_zero] at eq
  rw[eq] at n k
  have pn:=right_ne_zero_of_mul n
  have yn:=Finset.prod_ne_zero_iff.mp pn
  rw[m.prod h.nz pn,h.noCost gd.le pr,zero_add,richV.prod_val _ _ yn] at k
  by_cases big:∃i,1≤m.val (h.α i).y
  ·obtain ⟨i,hi⟩:=big
   have b (j:Fin d) (_:j∈Finset.univ):0≤min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (yn j (Finset.mem_univ _)))
   exact (le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at big
  simpa only [fun i=>min_eq_right (big i).le] using k
theorem uDjH (u:Pair m) (low:(B.coeff e).eval 0=0) (tp:0≤m.val u.y)
  (ne:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)≤m.val (form (B.map ι) e u.x u.y):=by
  refine richV.val ?_ ne
  unfold form
  refine richV.sum _ fun i hi=>?_
  rw[coeff_map]
  have x0:richV m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  ·subst i
   rw[Nat.sub_self,pow_zero,mul_one]
   exact ((uBPP m low).mul x0).mono (by simp)
  have h:=Finset.mem_range.mp hi
  have yt:richV m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)≤((e-i:ℕ):ℝ):=by exact_mod_cast (show 1≤e-i by omega)
   exact ((show richV m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left tp w))
  exact ((richV.pol m _).dot x0).dot yt
theorem uAo9 (a b:Point m) (pos:0<m.val a.pt.y)
  (hz:b.pt.y≠0∧m.val b.pt.y=0):¬0<a.depth b:=by
   intro h
   let r:Point m:=⟨far m,1,one_pos⟩
   have ra:0<r.depth a:=by
    rw[Point.near]
    simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero]
    exact .inr pos
   have rb:0<r.depth b:=(lt_min ra h).trans_le ((Point.paths m).tree r a b)
   rw[Point.near] at rb
   simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero] at rb
   exact (lt_irrefl 0) ((rb.resolve_left hz.1).trans_le hz.2.le)
namespace Inputs
variable {I:Type} {P Q:I→ L[X]} {a k M:I→ℕ}
theorem uAlW [Infinite L] (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R) (mr:∀i,(M i:ℝ)≤ R)
  (low:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0) (j:Fin d):
  (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain ⟨b,β,bn,ask,price⟩:=v.chargeRoot m pos h r rp mr j
   exact ⟨b,β,bn,ask,price.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:Point m:=⟨seed m 0,1,one_pos⟩
  have sp:s.pt.y≠0∧m.val s.pt.y=0:=⟨one_ne_zero,richV.one m⟩
  have so:¬0<(h.points R rp j).depth s:=uAo9 _ _ p sp
  have nz:(Point.paths m).d (h.points R rp j) s=0:=le_antisymm (le_of_not_gt so) ((Point.paths m).nn _ _)
  refine ⟨0,fun _=>s,le_rfl,fun i e=>(uAo9 (h.points R rp j) (v.tag m pos i) p
     (normalized m (qu i)) e).elim,?_⟩
  simp only[nz,Finset.sum_const_zero,add_zero,sub_nonneg]
  exact uDjH _ low p.le ((credit h r v.bd v.rn).1 j)
end Inputs
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem uDhu [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.uAlW m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=ux5 trial v.pq pm sh (.inr (.inr (.inl rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,uAmw h gd pr low]
theorem uDhs [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
 exact (v.restrict r).uDhu (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
theorem uDhx [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.uAlW m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov:=ux5 trial v.pq pm sh (.inr (.inr (.inr rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,uAmw h gd pr low]
theorem uDhw [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 2) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
 exact (v.restrict r).uDhx (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end Inputs

end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
end
