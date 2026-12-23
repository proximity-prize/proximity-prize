import ProximityPrize.SubmissionBinaryLower.TShape60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open Polynomial B6407NativePlace B6430Wall1Hasse2
open scoped BigOperators Classical
section
set_option maxHeartbeats 360000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def twist (a:F) (p:F[X]):=hasseDeriv 2 p+C a*p.derivative
lemma tw_mul (a:F) (p q:F[X]) :
  twist a (p*q)=p*twist a q+p.derivative*q.derivative+twist a p*q:=by
 unfold twist
 rw[hasseDeriv_mul,derivative_mul]
 have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[h]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,
  hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one]
 ring
lemma tw_add (a:F) (p q:F[X]):twist a (p+q)=twist a p+twist a q:=by
 unfold twist
 rw[map_add,map_add,mul_add]
 ring
lemma tw_four (a:F) (p q:F[X]):twist a (p^4*q)=p^4*twist a q:=by
 have h1:(p^4).derivative=0:=by
  rw[←hasseDeriv_one]
  exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) p
 have h2:hasseDeriv 2 (p^4)=0:=hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) p
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero]
lemma tw_sq (a x:F) (p:F[X]) :
  twist a ((X-C x)^2*p)=(X-C x)^2*twist a p+p:=by
 have h1:((X-C x)^2).derivative=0:=by
  rw[← hasseDeriv_one]
  exact hasseDeriv_pow_two_pow_of_not_dvd 1 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^2)=1:=by
  have hh:=hasseDeriv_sq_even 1 (X-C x:F[X])
  simpa only [mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] using hh
 rw[tw_mul]
 simp only[twist,h1,h2,zero_mul,mul_zero,add_zero,one_mul]
lemma tw_Y (a:F) (p q:F[X]):twist (a^2) (alphaY (C a) p q)=0:=by
 have h0:twist (a^2) (p^4)=0:=by
  unfold twist
  have h1:(p^4).derivative=0:=by
   rw[← hasseDeriv_one]
   exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) p
  have h2:hasseDeriv 2 (p^4)=0:=hasseDeriv_pow_two_pow_of_not_dvd 2 2 (by decide) p
  rw[h1,h2,mul_zero,add_zero]
 have h1:hasseDeriv 2 (X:F[X])=0 :=
  hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X];decide)
 have h2:twist (a^2) (X^2)=1:=by
  have hd:((X:F[X])^2).derivative=0:=by
   rw[←hasseDeriv_one]
   exact hasseDeriv_pow_two_pow_of_not_dvd 1 1 (by decide) _
  have hh:=hasseDeriv_sq_even 1 (X:F[X])
  rw[twist,hd,mul_zero,add_zero]
  simpa only [mul_one,hasseDeriv_one,derivative_X,one_pow] using hh
 have h3:twist (a^2) (C (a^2))=0:=by
  rw[twist,derivative_C,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp),mul_zero,add_zero]
 rw[alphaY,tw_add,h0,tw_four,tw_add,←map_pow,tw_mul,h3,derivative_C,h2]
 simp only[twist,h1,derivative_X,mul_one,zero_mul,add_zero,zero_add,CharTwo.add_self_eq_zero,mul_zero]
lemma tw_bound (a x:F) (p:F[X]) (h:twist a p≠0) :
  4*(p.rootMultiplicity x/4)≤(twist a p).rootMultiplicity x:=by
 let n:=p.rootMultiplicity x/4
 have d:(X-C x)^(4*n)∣p :=
  (pow_dvd_pow _ (Nat.mul_div_le _ _)).trans (pow_rootMultiplicity_dvd p x)
 obtain ⟨u,hu⟩:=d
 apply (le_rootMultiplicity_iff h).mpr
 change (X-C x)^(4*n)∣twist a p
 rw[hu,mul_comm 4 n,pow_mul,tw_four]
 exact dvd_mul_right _ _
lemma tw_sharp (a x:F) (p:F[X]) (h:2≤p.rootMultiplicity x % 4) (pn:p≠0) :
  twist a p≠0∧p.rootMultiplicity x≤(twist a p).rootMultiplicity x+2:=by
 let n:=p.rootMultiplicity x/4
 let j:=p.rootMultiplicity x % 4-2
 let z:=X-C x
 have he:p.rootMultiplicity x=4*n+2+j:=by unfold n j; omega
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd p x
 have eq:p=(z^n)^4*(z^2*(z^j*u)):=by
  rw[← pow_mul,mul_comm n,← mul_assoc,← mul_assoc,← pow_add,← pow_add,←he]; exact hu
 have de:twist a p=(z^n)^4*(z^2*twist a (z^j*u)+z^j*u):=by
  rw[eq,tw_four,tw_sq]
 have hz:z≠0:=X_sub_C_ne_zero x
 have nh:twist a p≠0:=by
  rw[de]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) ?_
  intro ht
  have dd:z^2∣z^j*u:=by
   rw[eq_neg_of_add_eq_zero_right ht]
   exact dvd_neg.mpr (dvd_mul_right _ _)
  have dh:z^(4*n+2+2)∣p:=by
   rw[eq,pow_add,pow_add,mul_assoc,mul_comm 4 n,pow_mul]
   exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dd)
  have hbig:=(le_rootMultiplicity_iff pn).mpr dh
  unfold j at he
  omega
 refine ⟨nh,?_⟩
 have dj:z^j∣z^2*twist a (z^j*u)+z^j*u:=by
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold j;omega)) _
 have dd:z^(4*n+j)∣twist a p:=by
  rw[de,pow_add,mul_comm 4 n,pow_mul]
  exact mul_dvd_mul_left _ dj
 have:=(le_rootMultiplicity_iff nh).mpr dd
 omega
lemma tw_sum [IsAlgClosed F] (a:F) (p:F[X]) (S:Finset F)
  (sub:p.roots.toFinset ⊆ S) :
  ∑ x∈S,(((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x)≤0:=by
 rw[Finset.sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,
  sum_multiplicities_eq_degree p S sub,sub_nonpos,Int.ofNat_le]
 apply (sum_multiplicities_le_degree _ S).trans
 apply (natDegree_add_le _ _).trans
 refine max_le (natDegree_hasseDeriv_le _ _) ?_
 apply (natDegree_mul_le.trans ?_)
 rw[natDegree_C,zero_add]
 exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
variable [PerfectRing F 2]
noncomputable def mpol (y:F[X]) (f:E):F[X] :=
 y*(ratModel f).num*(ratModel f).denom^3
lemma mpol_ne {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0):mpol y f≠0 :=
 mul_ne_zero (mul_ne_zero yn (RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)))
  (pow_ne_zero _ (ratModel f).denom_ne_zero)
noncomputable def twcost (a:F) (p:F[X]) (x:F):ℤ :=
 ((twist a p).rootMultiplicity x:ℤ)-p.rootMultiplicity x
lemma mpol_ord {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x:F) :
  ((mpol y f).rootMultiplicity x:ℤ) =
    y.rootMultiplicity x+ord x f+4*((ratModel f).denom.rootMultiplicity x:ℤ):=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have pn:P≠0:=RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr fn)
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have hm:mpol y f=y*P*Q*Q*Q:=by change y*P*Q^3=_;ring
 change _=(y.rootMultiplicity x:ℤ)+((P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x) +
   4*(Q.rootMultiplicity x:ℤ)
 rw[hm,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn pn) qn) qn),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn pn) qn),rootMultiplicity_mul (mul_ne_zero yn pn)]
 omega
lemma tw_local {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (x a:F) :
  let p:=mpol y f
  let m:=((y.rootMultiplicity x:ℤ)+ord x f)%4
  (twist a p=0 → m≤1) ∧
  (twist a p≠0 → -2≤twcost a p x ∧ -m≤twcost a p x):=by
 intro p m
 have hm:m=(p.rootMultiplicity x:ℤ)%4:=by
  dsimp only[p,m];rw[mpol_ord yn fn];omega
 have hs:=fun h => tw_sharp a x p h (mpol_ne yn fn)
 constructor
 ·intro hz
  by_contra! ng
  exact (hs (by omega)).1 hz
 intro hn
 unfold twcost
 have hb:=tw_bound a x p hn
 by_cases h:2≤p.rootMultiplicity x % 4
 ·have:=(hs h).2
  omega
 omega
lemma tw_near {y:F[X]} {f:E} (yn:y≠0) (fn:f≠0) (fp:f+1≠0)
  (x a:F) (hu:ord x f=0) (ty:twist a y=0) (nz:twist a (mpol y f)≠0) :
  4*(((y.rootMultiplicity x:ℤ)+ord x (f+1))/4) ≤
   y.rootMultiplicity x+twcost a (mpol y f) x:=by
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 have qn:Q≠0:=(ratModel f).denom_ne_zero
 have eq:f+1=ι (P+Q)/ι Q:=by
  have fr:f=ι P/ι Q:=by
   apply ratModel.injective
   rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
   exact (ratModel f).num_div_denom.symm
  have ne:ι Q≠0:=by
   intro h;exact qn (IsFractionRing.injective F[X] E (by rw[h,map_zero]))
  rw[map_add,add_div,div_self ne,←fr]
 have nn:P+Q≠0:=by
  intro h;apply fp;rw[eq,h,map_zero,zero_div]
 let r:=y*(P+Q)*Q^3
 have eq':twist a r=twist a (mpol y f):=by
  have hr:r=mpol y f+Q^4*y:=by change y*(P+Q)*Q^3=y*P*Q^3+Q^4*y;ring
  rw[hr,tw_add,tw_four,ty,mul_zero,add_zero]
 have h:=tw_bound a x r (by rw[eq'];exact nz)
 rw[eq'] at h
 have rm:(r.rootMultiplicity x:ℤ)=y.rootMultiplicity x+ord x (f+1) +
   4*(Q.rootMultiplicity x:ℤ):=by
  have hr:r=y*(P+Q)*Q*Q*Q:=by unfold r;ring
  rw[hr,rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero yn nn) qn) qn),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero yn nn) qn),rootMultiplicity_mul (mul_ne_zero yn nn),
   eq,ord_fraction x nn qn]
  omega
 unfold twcost
 have ho:=mpol_ord yn fn x
 change ((mpol y f).rootMultiplicity x:ℤ)=_+_+4*(Q.rootMultiplicity x:ℤ) at ho
 omega
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
structure HPass (g u n y:ℤ):Prop where
 hl : -2≤y
 h0:g=0 → u%4=0 → 0≤y
 h1:u%4=0 → -1≤y
 hs:g=8 → 0<u → u%4=1 → 0≤y
 hn:u=0 → 0<n → n-2≤y∧(4≤n → 3≤y)
def HFlat (g z u n d:ℤ):Prop :=
 u=0 → 0<n → z=0 → g=8 → 4≤d∧(4≤n → 12≤d)
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma add_one {f:E} (df:rationalDerivative f≠0):f+1≠0:=by
 intro h
 have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 apply df
 rw[e,← map_one (algebraMap F[X] E),rationalDerivative_algebraMap,derivative_one,map_zero]
theorem hpass (x:F) (J e:F[X]) (Jn:J≠0) (en:e≠0)
   (f:E) (fn:f≠0) (df:rationalDerivative f≠0)
   (g z:ℤ) (gm:g=8*(J.rootMultiplicity x:ℤ)) (zm:z=8*(e.rootMultiplicity x:ℤ)) :
  let m:=hasseR J e (ratModel f).num (ratModel f).denom
  (m≠0 → HPass g (ord x f) (ord x (f+1)) (ord x m - |ord x f|)) ∧
  (m=0 → HFlat g z (ord x f) (ord x (f+1)) (2*ord x (rationalDerivative f/f))):=by
 intro m
 obtain ⟨pn,qn,cop,ofr,lr,_,nu⟩:=ratModel_root_relations f fn
 have no:=nu (add_one df) x
 constructor
 ·intro nz
  refine ⟨?_,?_,?_,?_,?_⟩
  ·exact hasse_h_always x Jn pn qn cop nz
  ·intro g0 h
   exact (hasse_h_four_dvd x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).2 (by omega)
  ·intro h
   exact (hasse_h_four_dvd x Jn pn qn cop nz (Int.dvd_iff_emod_eq_zero.mpr h)).1
  ·intro g8 hp h
   exact hasse_h_simple_J_mod1 x Jn pn qn cop nz (by omega) hp h
  ·intro u0 np
   have hn:=hasse_h_near_nu x Jn pn qn cop nz u0
   rw[u0,abs_zero,sub_zero,no u0]
   rw[no u0] at np
   exact ⟨hn.1 (by omega),fun ge => hn.2 (by omega)⟩
 ·intro hz u0 np z0 g8
  obtain ⟨wn,wo⟩:=lr df
  have hn:=hasse_zero_R_simple_J_near x Jn en pn qn cop wn hz (by omega) (by omega) u0
  rw[wo x,u0,abs_zero,sub_zero,no u0]
  rw[no u0] at np
  have h2:=hn.1 (by omega)
  have h6:=hn.2
  omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma puh0 (st:Site i b v k r e w) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k)
  (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (hl : -2≤y)
  (tw : -((k-r+w+e)%4)≤y) :
  0≤18*k+21*r-9*e-6*w-17*g+12*d+85*i-36*b-46*v+5*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma puh1 (st:Site i b v k r e w) (ge:4≤g) (dv8:g%8=0) (sep : -1≤d) (ve:v=1 → e=1)
  (gr:g≤r) (hl : -2≤y) :
  0≤18*k+21*r-9*e-6*w-17*g+12*d+85*i-36*b-46*v+5*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma puh2 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (ve:v=1 → e=1)
  (vr:v=1 → 2≤r) (kn:k=r-w) (lg:g-d≤r+i)
  (tn:4*((e+a+2*g-w-r)/4)≤e+y∨4*((2*e+2*g-r-i+1)/8)≤e+y) :
  0≤18*k+21*r-9*e-6*w-17*g+12*d+85*i-36*b-46*v+5*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 by_contra! bad
 by_cases bc0:(2*e+2*g-r-i+1)/8-2*(g/8)≤-1
 ·by_cases bc1:(r-e)/2≤1<;>omega
 have bc1:(r-e)/2≤0:=by omega
 by_cases bc2:k≤0<;>omega
lemma puh3 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (sep : -1≤d)
  (va:v=1 → a=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) (hl : -2≤y)
  (tw : -((k-r+w+e)%4)≤y) :
  0≤18*k+21*r-9*e-6*w-17*g+12*d+85*i-36*b-46*v+5*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 by_contra! bad
 by_cases bc0:3*r-2*g-e≤-2
 ·by_cases bc1:i≤0
  ·by_cases hv:v=1
   ·have:=va hv;omega
   ·omega
  ·by_cases hv:v=1
   ·have:=va hv;omega
   ·by_cases hg1:g/8≤1
    ·by_cases hre:(r-e)/2≤2 <;> omega
    ·omega
 have bc1:3≤(r-e)/2:=by omega
 by_cases bc2:(g)/8≤1
 ·by_cases bc3:(k-r+w+e)/4≤2
  ·have bc4:2≤(k-r+w+e)/4:=by omega
   by_cases bc5:v≤0<;>omega
  by_cases bc4:k≤7<;>omega
 by_cases bc3:3*r-2*g-e≤0
 ·have bc4:11≤k:=by omega
  by_cases bc5:(g)/8≤2
  ·by_cases bc6:w≤21<;>omega
  by_cases bc6:r≤16<;>omega
 have bc4:6≤(r-e)/2:=by omega
 by_cases bc5:(g)/8≤2<;>omega
end
section
lemma pll0 (st:Site i b v k r e w)
  (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))) (g0:g=0)
  (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k))
  (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤44*k+44*r-24*e-9*w-43*g+44*d+120*i-6*b-106*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pll1 (st:Site i b v k r e w) (ge:4≤g) (dv16:g%16=0)
  (dp:(-2≤d∧(d<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))) (gr:g≤r)
  (fd:5*g≤4*r∨2*g≤w+r) :
  0≤44*k+44*r-24*e-9*w-43*g+44*d+120*i-6*b-106*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pll2 (st:Site i b v k r e w) (ge:4≤g) (dv16:g%16=0) (ve:v=1 → e=1)
  (vr:v=1 → 2≤r) (kn:k=r-w) (lg:g-d≤r+i) :
  0≤44*k+44*r-24*e-9*w-43*g+44*d+120*i-6*b-106*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pll3 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv16:g%16=0) (wm:w=2*g+a-r)
  (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) :
  0≤44*k+44*r-24*e-9*w-43*g+44*d+120*i-6*b-106*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:16≤g:=by omega
 by_contra! bad
 have bc0:11≤r:=by omega
 have bc1:5≤(g)/3:=by omega
 by_cases bc2:3*r-2*g-e≤-2
 ·by_cases bc3:(g)/16≤1<;>omega
 by_cases bc3:(k-r+w)/4≤4
 ·have bc4:6≤(r-e)/2:=by omega
  by_cases bc5:(g)/16≤1<;>omega
 by_cases bc4:(g)/16≤1
 ·have bc5:v≤0:=by omega
  have bc6:k≤11:=by omega
  by_cases bc7:(r-e)/2≤5<;>omega
 have bc5:v≤0:=by omega
 have bc6:1≤a:=by omega
 by_cases bc7:3*r-2*g-e≤0<;>omega
end
section
lemma pf30 (st:Site i b v k r e w) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k)
  (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤29*k+48*r-20*e-18*w-28*g+28*d+114*i-13*b-87*v+3*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf31 (st:Site i b v k r e w) (ge:4≤g) (dv8:g%8=0) (sep : -1≤d) (gr:g≤r)
  (wc:w≤2*r+i) :
  0≤29*k+48*r-20*e-18*w-28*g+28*d+114*i-13*b-87*v+3*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf32 (st:Site i b v k r e w) (ge:4≤g) (dv8:g%8=0) (vr:v=1 → 2≤r) (kn:k=r-w)
  (lg:g-d≤r+i) :
  0≤29*k+48*r-20*e-18*w-28*g+28*d+114*i-13*b-87*v+3*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf33 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (sep : -1≤d)
  (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤29*k+48*r-20*e-18*w-28*g+28*d+114*i-13*b-87*v+3*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 have bc0:0≤3*r-2*g-e:=by omega
 have bc1:3≤(r-e)/2:=by omega
 by_cases bc2:(g)/16≤0
 ·by_cases bc3:v≤0
  ·by_cases bc4:k≤5<;>omega
  by_cases bc4:e≤0<;>omega
 by_cases bc3:v≤0<;>omega
end
section
lemma pzh0 (st:Site i b v k r e w) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k)
  (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤30*k+51*r-21*e-18*w-30*g+30*d+100*i-100*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pzh1 (st:Site i b v k r e w) (ge:4≤g) (dv8:g%8=0) (sep : -1≤d) (gr:g≤r)
  (wc:w≤2*r+i) :
  0≤30*k+51*r-21*e-18*w-30*g+30*d+100*i-100*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pzh2 (st:Site i b v k r e w) (vr:v=1 → 2≤r) (kn:k=r-w) (lg:g-d≤r+i) :
  0≤30*k+51*r-21*e-18*w-30*g+30*d+100*i-100*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pzh3 (st:Site i b v k r e w) (an:0≤a) (sep : -1≤d) (wm:w=2*g+a-r)
  (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) (odd:d<0 → (k-r+w)%2=1)
  (t0:(k-r+w+e)%4≤1) :
  0≤30*k+51*r-21*e-18*w-30*g+30*d+100*i-100*v:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w+e)/4-(r-e)/2≤0
 ·by_cases bc1:(k-r+w)/2-(r-e)≤-1
  ·by_cases bc2:v≤0
   ·by_cases bc3:3*r-2*g-e≤0<;>omega
   have bc3:(k-r+w+e)/4-(r-e)/2≤-1:=by omega
   by_cases bc4:e≤0<;>omega
  by_cases bc2:3*((k-r+w+e)/4)-g≤-1<;>omega
 by_cases bc1:3*r-2*g-e≤-2<;>omega
end
section
lemma pf20 (st:Site i b v k r e w) (an:0≤a) (g0:g=0) (wi:w≤r+i)
  (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤66*k+22*r-4*e-40*w-12*g+12*d+150*i-36*b-106*v+7*(a-a%2)+12*(g-g%8):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf21 (st:Site i b v k r e w) (an:0≤a) (sep : -1≤d) (wf:w≤r+i∨w=2*g+a-r)
  (gr:g≤r) (ge:4≤g) (dv4:g%4=0) :
  0≤66*k+22*r-4*e-40*w-12*g+12*d+150*i-36*b-106*v+7*(a-a%2)+12*(g-g%8):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf22 (st:Site i b v k r e w) (an:0≤a) (kn:k=r-w) (lg:g-d≤r+i) (ge:4≤g) :
  0≤66*k+22*r-4*e-40*w-12*g+12*d+150*i-36*b-106*v+7*(a-a%2)+12*(g-g%8):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pf23 (st:Site i b v k r e w) (an:0≤a) (sep : -1≤d) (wm:w=2*g+a-r)
  (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) (ge:4≤g) (dv4:g%4=0) :
  0≤66*k+22*r-4*e-40*w-12*g+12*d+150*i-36*b-106*v+7*(a-a%2)+12*(g-g%8):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cut:g=4∨g=8∨g=12∨g=16∨20≤g:=by omega
 rcases cut with rfl|rfl|rfl|rfl|large<;>first | omega | grind -ring
end
section
variable {D:ℤ} {j l:ℕ}
theorem frf2 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0≤66*k+22*r-4*e-40*w-12*g+12*D+150*i-36*b-106*v+7*(a-a%2)+12*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have dv4:g%4=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have sep : -1≤D:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pf20 st an g0 wi zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pf21 st an sep wf gr ge dv4
 ·exact pf22 st an kn lg ge
 exact pf23 st an sep wm wv wp ge dv4
theorem frf3 (ft:Frame 3 0 i b v k r e w g a z u n D) :
  0≤29*k+48*r-20*e-18*w-28*g+28*D+114*i-13*b-87*v+3*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have sep : -1≤D:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pf30 st g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pf31 st ge dv8 sep gr wc
 ·exact pf32 st ge dv8 vr kn lg
 exact pf33 st an ge dv8 sep wm wv wp
theorem fruh (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0≤18*k+21*r-9*e-6*w-17*g+12*D+85*i-36*b-46*v+5*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have sep : -1≤D:=by omega
 have tw : -((k-r+w+e)%4)≤y:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact puh0 st g0 wi zero z3 zl hl tw
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact puh1 st ge dv8 sep ve gr hl
 ·have tn:4*((e+a+2*g-w-r)/4)≤e+y∨4*((2*e+2*g-r-i+1)/8)≤e+y:=by
   have h:=near un
   omega
  exact puh2 st an ge dv8 ve vr kn lg tn
 exact puh3 st an ge dv8 sep va wm wp hl tw
theorem frzh (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (t:(e+u)%4≤1) :
  0≤30*k+51*r-21*e-18*w-30*g+30*D+100*i-100*v:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have sep : -1≤D:=by omega
 have t0:(k-r+w+e)%4≤1:=by omega
 have odd:D<0 → (k-r+w)%2=1:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pzh0 st g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pzh1 st ge dv8 sep gr wc
 ·exact pzh2 st vr kn lg
 exact pzh3 st an sep wm wv wp odd t0
theorem frll (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) :
  0≤44*k+44*r-24*e-9*w-43*g+44*((2:ℤ)^l*D)+120*i-6*b-106*v:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:(-2≤((2:ℤ)^l*D)∧(((2:ℤ)^l*D)<0 → (k-r+w)%4=2))∨(32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*((2:ℤ)^l*D))):=by
  by_cases h:l=1
  ·exact .inl (de.1 h)
  ·exact .inr (de.2 (by omega))
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pll0 st dp g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pll1 st ge dv16 dp gr fd
 ·exact pll2 st ge dv16 ve vr kn lg
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact pll3 st an ge dv16 wm wv wp bl
end
section
lemma pu30 (st:Site i b v k r e w) (an:0≤a) (ll : -2≤d∧(d<0 → (k-r+w)%4=2)) (g0:g=0)
  (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zd:z%8=0)
  (ord:2*u=z+k-r+w) (hl : -2≤y) (h0:u%4=0 → 0≤y) :
  0≤120*k+115*r-45*e-80*w-59*g+26*d+400*i-92*b-276*v+6*(a-a%2)+19*(g-g%16)+88*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pu31 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (wf:w≤r+i∨w=2*g+a-r) (gr:g≤r) (wc:w≤2*r+i) (zz:z=0)
  (ord:2*u=z+k-r+w) (hl : -2≤y) (hs:g=8 → 0<u → u%4=1 → 0≤y) :
  0≤120*k+115*r-45*e-80*w-59*g+26*d+400*i-92*b-276*v+6*(a-a%2)+19*(g-g%16)+88*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have g8:8≤g:=by clear * - ge dv8;omega
 have cg:g%16≤8:=by clear * - dv8;omega
 have az:0≤a-a%2:=by clear * - an;omega
 have re:e≤r:=by clear * - er rn eu;omega
 have lb:=dl.1
 by_contra! bad
 have one:g=8:=by
  clear * - bad ge g8 dv8 cg az lb ii iv vn bi bn so k0 rn re eu en gr wc hl;omega
 subst g
 have r0:8≤r∧r≤9:=by
  clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en gr wc wf an;omega
 obtain ⟨lo,hi⟩:=r0
 subst z
 have iu:i=0:=by
  clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en gr wc wf an;omega
 subst i
 have uu:1≤u∧u≤10:=by
  clear * - bad az lb hl iv vn bi bn so k0 rn eu en gr wc wf an ord;omega
 obtain ⟨up,uu⟩:=uu
 have y0:y<0:=by clear * - bad az lb iv vn bi bn so k0 rn eu en gr wc wf an;omega
 have hm:u%4≠1:=fun h => (not_le.mpr y0) (hs rfl up h)
 clear hs
 interval_cases r<;>first | omega | (interval_cases u<;>first | omega | (by_cases hv:v=0<;>omega))
lemma pu32 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (kn:k=r-w)
  (lg:g-d≤r+i) (nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n) (hn:n-2≤y∧(4≤n → 3≤y)) :
  0≤120*k+115*r-45*e-80*w-59*g+26*d+400*i-92*b-276*v+6*(a-a%2)+19*(g-g%16)+88*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 have bc0:(g)/8≤1:=by omega
 have bc1:k≤1:=by omega
 by_cases bc2:v≤0<;>omega
lemma pu33 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) (zz:z=0) (ord:2*u=z+k-r+w) (hl : -2≤y)
  (h1:u%4=0 → -1≤y) (hs:g=8 → 0<u → u%4=1 → 0≤y) :
  0≤120*k+115*r-45*e-80*w-59*g+26*d+400*i-92*b-276*v+6*(a-a%2)+19*(g-g%16)+88*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have g8:8≤g:=by clear * - ge dv8;omega
 have cg:g%16≤8:=by clear * - dv8;omega
 have az:0≤a-a%2:=by clear * - an;omega
 have re:e≤r:=by clear * - er rn eu;omega
 have lb:=dl.1
 by_contra! bad
 have ms:g=8∨g=16∨g=24∨g=32∨g=40:=by
  clear * - bad ge g8 dv8 cg az lb hl ii iv vn bi bn so k0 rn eu en wm wv an;omega
 subst z
 rcases ms with rfl|rfl|rfl|rfl|rfl
 ·have bu:3≤u∧u≤6:=by
   clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp ord;omega
  obtain ⟨bu,cu⟩:=bu
  have rr:5≤r∧r≤8:=by
   clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp;omega
  obtain ⟨lo,hi⟩:=rr
  interval_cases u<;>first | omega | (interval_cases r<;>first | omega | (by_cases hv:v=0<;>omega))
 ·have hr:r=11:=by
   clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp;omega
  subst r
  first | omega | grind -ring
 ·have hr:16≤r∧r≤17:=by
   clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp;omega
  obtain ⟨lo,hi⟩:=hr
  interval_cases r<;>first | omega | grind -ring
 ·clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp;omega
 ·clear * - bad az lb hl ii iv vn bi bn so k0 rn eu en wm wv an wp;omega
end
section
lemma pz30 (st:Site i b v k r e w) (an:0≤a) (ll : -2≤d∧(d<0 → (k-r+w)%4=2)) (g0:g=0)
  (wi:w≤r+i) (zero:w<0 → -w≤k) :
  0≤146*k+52*r-18*e-50*w-72*g+48*d+396*i-124*b-196*v+4*(a-a%2)+36*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma pz31 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (ev:(k-r+w)%2=0) :
  0≤146*k+52*r-18*e-50*w-72*g+48*d+396*i-124*b-196*v+4*(a-a%2)+36*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have g8:8≤g:=by clear * - ge dv8;omega
 have cg:g%16≤8:=by clear * - dv8;omega
 have az:0≤a-a%2:=by clear * - an;omega
 have re:e≤r:=by clear * - er rn eu;omega
 have lb:=dl.1
 by_contra! bad
 have one:g=8:=by
  clear * - bad ge g8 dv8 cg az lb ii iv vn bi bn so k0 rn re eu en gr far;omega
 subst g
 have reg:i=0∧v=0∧d<0∧8≤r∧r≤11∧3≤k∧k≤5:=by
  clear * - bad az lb ii iv vn bi bn so k0 rn eu en gr far
  omega
 obtain ⟨rfl,rfl,dd,r0,r1,k3,k5⟩:=reg
 have t:k-r+w = -2∨k-r+w=2∨k-r+w=6:=by
  clear * - bad az lb bi bn so k0 rn eu en gr far ev k3 k5 r0 r1 dl dd;omega
 clear dl ev
 rcases t with ht|ht|ht<;>first | omega | interval_cases k<;>omega
lemma pz32 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (kn:k=r-w)
  (lg:g-d≤r+i) (nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n) (hz:g=8 → 4≤d∧(4≤n → 12≤d)) :
  0≤146*k+52*r-18*e-50*w-72*g+48*d+396*i-124*b-196*v+4*(a-a%2)+36*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 have bc0:(g)/16≤0:=by omega
 by_cases bc1:w≤2
 ·have bc2:2≤(r-e)/2:=by omega
  have bc3:1≤v:=by omega
  by_cases bc4:k≤2<;>omega
 have bc2:2≤(r-e)/2:=by omega
 by_cases bc3:k≤1
 ·by_cases bc4:i≤0<;>omega
 by_cases bc4:v≤0<;>omega
lemma pz33 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (ev:(k-r+w)%2=0) :
  0≤146*k+52*r-18*e-50*w-72*g+48*d+396*i-124*b-196*v+4*(a-a%2)+36*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have g8:8≤g:=by clear * - ge dv8;omega
 have cg:g%16≤8:=by clear * - dv8;omega
 have az:0≤a-a%2:=by clear * - an;omega
 have re:e≤r:=by clear * - er rn eu;omega
 have lb:=dl.1
 by_contra! bad
 have one:g=8:=by
  clear * - bad ge g8 dv8 cg az lb ii iv vn bi bn so k0 rn re eu en wm wv an;omega
 subst g
 by_cases gr:8≤r
 ·have far:2*8≤w+r∨2*8-i≤r:=Or.inl (by omega)
  exact (not_le.mpr bad) (pz31 ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩ an ge dv8 dl gr far ev)
 have r0:5≤r:=by clear * - wm wv an ii iv vn;omega
 interval_cases r<;>first | omega | grind -ring
end
section
variable {D:ℤ} {j l:ℕ}
theorem fru3 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0≤120*k+115*r-45*e-80*w-59*g+26*(2*D)+400*i-92*b-276*v+6*(a-a%2)+19*(g-g%16)+88*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have zd:z%8=0:=Int.dvd_iff_emod_eq_zero.mp zd
 have ll : -2≤2*D∧(2*D<0 → (k-r+w)%4=2):=by omega
 have dl : -2≤2*D ∧ -((k-r+w)%4)≤2*D:=by omega
 have ev:(k-r+w)%2=0:=by omega
 obtain ⟨hl,h0z,h1,hs,hnu⟩:=hp
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0:=h0z g0
  exact pu30 st an ll g0 wi zero z3 zd ord hl h0
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pu31 st an ge dv8 dl wf gr wc zz ord hl hs
 ·have nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by omega
  have hn:=hnu un np
  exact pu32 st an ge dv8 kn lg nv hn
 exact pu33 st an ge dv8 dl wm wv wp zz ord hl h1 hs
theorem frz3 (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)) :
  0≤146*k+52*r-18*e-50*w-72*g+48*(2*D)+396*i-124*b-196*v+4*(a-a%2)+36*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 simp only[pow_zero,pow_one,one_mul] at ord cs
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have zd:z%8=0:=Int.dvd_iff_emod_eq_zero.mp zd
 have ll : -2≤2*D∧(2*D<0 → (k-r+w)%4=2):=by omega
 have dl : -2≤2*D ∧ -((k-r+w)%4)≤2*D:=by omega
 have ev:(k-r+w)%2=0:=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pz30 st an ll g0 wi zero
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pz31 st an ge dv8 dl gr far ev
 ·have nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by omega
  have hz:=hf un np zz
  exact pz32 st an ge dv8 kn lg nv hz
 exact pz33 st an ge dv8 dl wm wv ev
