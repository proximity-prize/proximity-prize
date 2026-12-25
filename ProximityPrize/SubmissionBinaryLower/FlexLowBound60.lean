import ProximityPrize.SubmissionBinaryLower.FlexFan60
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1200000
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
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem fanTermLow66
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
private theorem fanRootLow66 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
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
private theorem fanHighLow66 {v y:E}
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
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(regular12 N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (2:ℕ)+1=3 from rfl] at ra
 exact ra
private theorem degreeDrop66 {L:Type} [Field L] {p:L[X]} (nz:p≠0)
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

private theorem derivativeHigh66 {v y:E}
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
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(f.derivative.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have hs:high 3 (φ X*V(y) f.derivative+V(y) h):=(hX.mul fh).add he
 simpa only [derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,hy,
   zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,comp_zero,coe_eval₂RingHom,
   eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,mul_one,eval₂_comp,yv] using hs

include N in
theorem slopeFanLow66 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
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
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=fanTermLow66 src cc small fe fd hd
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
  apply fanRootLow66 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact fanHighLow66 N src cc yv hv (slo i)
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
   exact derivativeHigh66 src cc fe yv hv he
  exact (mem_roots nz).mp (Multiset.mem_toFinset.mp (fanRootLow66 nz jt je jl qn ve hg))
 refine ⟨(T.map (evalRingHom 0)).roots.toFinset,degreeDrop66 tn deg _ (root i ip) der,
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
theorem slopeFanLow60 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0):
  fan54 P Q p 3:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=fanTermLow66 src cc small fe fd hd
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
  apply fanRootLow66 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact fanHighLow66 N src cc yv hv (slo i)
 intro i l ip lp same
 obtain ⟨n,e⟩:=de i ip
 obtain ⟨m,a⟩:=de l lp
 have d:X∣R i*Q l-Q i*R l:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff n m).mp same
 rw[e,a,show (C x*Q i+X*R i)*Q l-Q i*(C x*Q l+X*R l)=X*(R i*Q l-Q i*R l) by ring,sq]
 exact mul_dvd_mul dvd_rfl d
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
section
theorem halfDual60 {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res ρ W:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,potential D r i=a i) (vt:∀i,potential D t i=1)
 (bill:∑i,(3*a i+V+c*p i)*r i≤res)
 (ect:∑i,(3*a i+W+c*p i)*t i≤e)
 (le:c≤6*η)
 (cov:∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+W*∑i,t i+c*∑i,t i*p i≤e ∧
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j≤
  3*η^2*ρ+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have dual:(∑i,a i*t i)=∑i,r i:=by
  simp only[←vr,potential,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=potential D t j*r j:=by
    simp only[potential,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[sym i j]; ring
   _=_:=by rw[vt,one_mul]
 constructor
 ·apply le_trans _ ect
  rw[←dual]
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have ve (i:I):potential D v i=a i+l:=by
  calc
   _=potential D r i+l*potential D t i:=by
    simp only[potential,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[vr,vt,mul_one]
 have hit:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have pay:(∑i,(3*(a i+l)+c*p i)*v i) ≤
   res+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[dual];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left bill _) _) _)
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v; ring))
 have h:=tangent54 v sym ve c _ _ η z ρ hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
theorem upperDual60 {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A ρ:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(ρ)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤ρ*A:=by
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
def lowCover60 (p:I→ℕ) (ρ:ℝ) (pair:I→I→ℝ):Prop:=
 ∀η:ℝ,∀u:I→ℝ,0≤η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,pair i j*u j)
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem lowDual60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s t₀ b₀:ℕ} (ts:t₀=1∨t₀=3) (vb:b₀≤V) (fd:f.natDegree≤s) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(t₀*a i+b₀)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0≤6*η) (cov0:lowCover60 p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤ρ ∧
   t₀*R+b₀*T≤s ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(Point.paths m).basal (v.tag m pos) (fun i=>(t₀:ℝ)*a i+b₀) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[←F.noCost fd fp]
  intro i _
  have cap:(t₀:ℝ)*a i+b₀≤(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by rcases ts with rfl|rfl<;>omega:t₀*a i+b₀≤M i)
  apply F.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=atLeast m (pay i)
  rw[form_map] at r0
  push_cast at r0
  exact r0
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with u|⟨_,_,_,u⟩
  ·exact .inl (u _)
  rw[u];split <;>simp
 unfold lowCover60 at cov0
 rw[eq] at cov0 ⊢
 have th:∑i,t i*p i≤ρ:=by
  rw[←mul_one ρ]
  exact upperDual60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp tn (fun i _=>(tv i).le) one_pos cov0
 let W:ℝ:=if t₀=1 then 3 else 1
 have bill:(∑i,(3*(a i:ℝ)+(V:ℝ)+0*p i)*l i)≤((resultant g B d e).rootMultiplicity 0:ℝ):=by
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+W*b₀+0*p i)*t i)≤W*s:=by
  rw[Fintype.card_fin] at tc
  have q:=mul_le_mul_of_nonneg_left tc (by unfold W;split <;>norm_num:0≤W)
  rw[Finset.mul_sum] at q
  apply le_trans _ q
  apply Finset.sum_le_sum
  intro i _
  rcases ts with rfl|rfl<;>norm_num[W]<;>exact le_of_eq (by ring)
 have a0:=halfDual60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le (cov0 η)
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_,?_⟩
 ·have vv:=a0.1
  rcases ts with rfl|rfl<;>norm_num[W] at vv ⊢<;>linarith only[vv]
 simpa only [sub_zero] using a0.2
end Inputs
end
section
def lowBase60 (e:ℕ):ℝ:=if e=13 then 101/2 else 341/5
def lowCorePrice62 (e:ℕ):ℝ:=if e=13 then 99/2 else 336/5
theorem lowPositive60 {e g:ℕ} {S D R T H U:ℝ}
 (hg:0<g) (he:13≤e) (hi:e≤15) (rn:0≤R) (hn:0≤H) (hr:H≤R) (tn:0≤T)
 (ut:U≤T) (dn:0≤D) (vol:3*R+2*(g:ℝ)*T≤e)
 {W ρ F:ℝ} (hw:H≤W) (hu:U≤ρ) (fn:0≤F)
 (kind:(W=1∧ρ=1)∨(W=2∧ρ=5/6)∨(W=3∧ρ=1/2) ∨
  (W=4∧ρ=1/2∧499/50≤F)∨(W=4∧ρ=1/2∧3≤D))
 (bd:∀l:ℝ,S≤3*(etaFlex60 e)^2*ρ+6*etaFlex60 e*H+recovery60 e*g-
     (2*(g:ℝ)+D)*R+6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):
 S≤lowCorePrice62 e+F:=by
 have gn:0≤(g:ℝ):=by positivity
 have dr:=mul_nonneg dn rn
 have ut':=mul_le_mul_of_nonneg_left ut gn
 have gu:=mul_le_mul_of_nonneg_left hu gn
 have gr:=mul_le_mul_of_nonneg_left hr gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 have gl:(1:ℝ)≤g:=by exact_mod_cast hg
 by_cases large:6≤g
 ·have gg:(6:ℝ)≤g:=by exact_mod_cast large
  have ru:ρ≤1:=by rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩<;>norm_num
  have r:=bd (2/3*g)
  have rr:=mul_nonneg gn rn
  interval_cases e
  all_goals norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r vol gv ⊢;linarith only[gg,r,ru,rr,rn,ut',vol,hr,dr,gv,fn]
 have gh:(g:ℝ)≤5:=by exact_mod_cast (by omega:g≤5)
 have box:=mul_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr hw)
 have floor:=mul_nonneg (sub_nonneg.mpr gl) hn
 rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,hf⟩|⟨rfl,rfl,hd⟩
 ·interval_cases e
  ·have r:=bd (887/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (847/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (97/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (223/200*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1049/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (233/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (48/25*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (427/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
  ·have r:=bd (1423/1000*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn]
 ·interval_cases e
  ·have r:=bd (262/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (39/20*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
  ·have r:=bd (487/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,hf]
 ·have dr':=mul_le_mul_of_nonneg_right hd rn
  interval_cases e
  ·have r:=bd (1019/500*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (236/125*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
  ·have r:=bd (473/250*g)
   norm_num[lowCorePrice62,recovery60,zFlex60,etaFlex60] at r gv ⊢
   linarith only[gl,gh,dr,gr,gv,r,hr,hn,hw,gu,box,floor,fn,dr']
