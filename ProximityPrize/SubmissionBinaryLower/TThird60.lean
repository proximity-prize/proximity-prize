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
set_option maxHeartbeats 2000000 in
theorem hasseZeroThree63 (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0) (hJ:J.rootMultiplicity x=0)
  (lower: -1≤(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))
  (residue:((P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ))%4=3) :
  -1≤ord x (hasseR J E P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|:=by
 have nz:hasseRNum J E P Q≠0:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 have hord:ord x (hasseR J E P Q) =
    ((hasseRNum J E P Q).rootMultiplicity x:ℤ) -
     ((J.rootMultiplicity x:ℤ)+(P.rootMultiplicity x:ℤ)):=by
  unfold hasseR
  rw[← map_mul,ord_fraction x nz (mul_ne_zero Jn Pn),
   rootMultiplicity_mul (mul_ne_zero Jn Pn)]
  push_cast;ring
 have either:P.rootMultiplicity x=0∨Q.rootMultiplicity x=0:=by
  by_contra! both
  have hP:X-C x∣P:=by
   rw[← pow_one (X-C x),← le_rootMultiplicity_iff Pn];omega
  have hQ:X-C x∣Q:=by
   rw[← pow_one (X-C x),← le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 rw[hord,hJ]
 rcases either with ep|eq
 ·have t:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1:=by omega
  rw[t,abs_neg,abs_one]
  omega
 rw[abs_of_nonneg (by omega)]
 let k:=P.rootMultiplicity x/4
 have hp:P.rootMultiplicity x=4*k+3:=by unfold k;omega
 let π:=X-C x
 let τ:=(π^k)^4
 have hd:π.derivative=1:=derivative_X_sub_C x
 have ds:(π^2).derivative=0:=by
  rw[←hasseDeriv_one]
  exact hasseDeriv_pow_two_pow_of_not_dvd 1 1 (by decide) _
 have dt:τ.derivative=0:=by
  rw[←hasseDeriv_one]
  exact hasseDeriv_pow_two_pow_of_not_dvd 2 1 (by decide) _
 obtain ⟨U,hu⟩:π^(4*k+3)∣P:=by
  have h:=pow_rootMultiplicity_dvd P x
  rwa[hp] at h
 have hp0:P=τ*(π^2*(π*U)):=by
  rw[hu]
  unfold τ
  ring
 have dp:P.derivative=τ*π^2*(U+π*U.derivative):=by
  rw[hp0,derivative_mul,dt,derivative_mul,ds,derivative_mul,hd]
  ring
 have dp2:hasseDeriv 2 P=τ*π*(U+π*(U.derivative+π*hasseDeriv 2 U)):=by
  have ht:twist 0 π=0:=by
   have hh:hasseDeriv 2 π=0:=hasseDeriv_eq_zero_of_lt_natDegree _ _
    (by unfold π;rw[natDegree_X_sub_C];decide)
   simp only[twist,hh,map_zero,zero_mul,add_zero]
  have h0:twist 0 P=hasseDeriv 2 P:=by simp only[twist,map_zero,zero_mul,add_zero]
  have hf:twist 0 P=τ*twist 0 (π^2*(π*U)):=by rw[hp0];exact tw_four 0 _ _
  have hs:twist 0 (π^2*(π*U))=π^2*twist 0 (π*U)+π*U:=tw_sq 0 x _
  rw[←h0,hf,hs,tw_mul,ht,hd]
  simp only[twist,map_zero,zero_mul,add_zero]
  ring
 let bat:=U.derivative*Q+π*(hasseDeriv 2 U*Q+U*hasseDeriv 2 Q)
 let bw:=U.derivative*Q+U*Q.derivative
 let bj:=J.derivative*U+J*U.derivative
 have ht:hasseT P Q=τ*π*(U*Q+π*bat):=by
  unfold hasseT bat
  rw[dp2,hp0]
  ring
 have hw:hasseW P Q=τ*π^2*(U*Q+π*bw):=by
  unfold hasseW bw
  rw[derivative_mul,dp,hp0]
  ring
 have hj:J.derivative*P+J*P.derivative=τ*π^2*(J*U+π*bj):=by
  unfold bj
  rw[dp,hp0]
  ring
 have jp:J*P=τ*π^3*(J*U):=by rw[hp0];ring
 have fac:hasseRNum J E P Q=τ^2*π^5*(
    hasseD 1 J E*(bat*(J*U)+U*Q*bj+bw*(J*U+π*bj))+
    hasseD 2 J E*((U*Q+π*bw)*(J*U))):=by
  unfold hasseRNum
  rw[mul_assoc (hasseT P Q) J P,mul_assoc (hasseD 2 J E*hasseW P Q) J P,ht,hw,hj,jp]
  linear_combination CharTwo.two_eq_zero (R:=F[X]) *
   (τ^2*π^4*(hasseD 1 J E*J*Q*U^2))
 have ho:τ^2*π^5=π^(8*k+5):=by unfold τ;ring
 rw[ho] at fac
 have dv:π^(8*k+5)∣hasseRNum J E P Q:=⟨_,fac⟩
 have le:8*k+5≤(hasseRNum J E P Q).rootMultiplicity x:=(le_rootMultiplicity_iff nz).mpr dv
 omega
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
 h3:g=0 → -1≤u → u%4=3 → -1≤y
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
  refine ⟨?_,?_,?_,?_,?_,?_⟩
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
  ·intro g0 lim mo
   exact hasseZeroThree63 x Jn pn qn cop nz (by omega) lim mo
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
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
variable {i b v k r e w g a z u n D y:ℤ}
private theorem pu30_63 (s:AstraLog6430.Site i b v k r e w)
  (wi:w≤r+i) (zero:w<0 → -w≤k)
  (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k))
  (te:(k-r+w)%2=0) (dl: -1≤D) (de:D<0 → (k-r+w)%4=2)
  (hl: -2≤y) (h0:k-r+w=0 → 0≤y) (h3:k-r+w= -2 → -1≤y)
  (bad:25*k+17*r-7*e-10*w+18*D+70*i-15*b-49*v+16*y<0):False:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=s
 have re:e≤r:=by clear * - en eu er rn;omega
 have rel:17*r-7*e+18*D+30*i-9*v+16*y<0:=by linarith only[bad,k0,so,bi]
 have rg:17*r+30*i<66:=by linarith only[rel,hl,dl,eu,iv,ii]
 have rr:r+i≤3:=by clear * - rg ii;omega
 have low: -3≤k-r+w:=by
  by_cases wn:w<0
  ·linarith only[zero wn,rr,ii]
  ·linarith only[wn,k0,rr]
 have up:k-r+w<2:=by
  by_cases vv:v=1
  ·obtain ⟨r2,w0,_⟩:=z3 vv
   linarith only[bad,r2,w0,re,bi,ii,vv,dl,hl]
  have vz:v=0:=by clear * - vv iv vn ii;omega
  linarith only[bad,wi,re,vz,dl,hl,bi,ii]
 have cases:k-r+w=0∨k-r+w= -2:=by clear * - te low up;omega
 have vr:v≤r:=by clear * - iv ii vn z3 rn;by_cases vv:v=1 <;> omega
 rcases cases with q|q
 ·have dn:0≤D:=by clear * - q de;omega
  linarith only[rel,dn,vr,re,rn,ii,h0 q]
 have yh:=h3 q
 have strong:17*r-7*e+30*i-9*v<34:=by linarith only[rel,yh,dl]
 have lr:2≤r+i:=by
  by_cases wn:w<0
  ·linarith only[zero wn,q,ii]
  ·linarith only[wn,q,k0]
 have rr:r=2∧i=0∧v=1:=by
  clear * - strong lr eu en er rn ii iv vn
  by_cases h:r=2 <;> omega
 obtain ⟨r2,iz,vv⟩:=rr
 obtain ⟨_,w0,wk⟩:=z3 vv
 clear * - wk w0 vv iz r2 q so bn
 by_cases wn:w<0 <;> omega

private theorem pu31_63 (s:AstraLog6430.Site i b v k r e w)
  (g8:8≤g) (gd:g%8=0) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r)
  (ve:v=1 → e=1) (te:(k-r+w)%2=0)
  (dl: -1≤D) (de:D<0 → (k-r+w)%4=2)
  (hl: -2≤y) (hs:g=8 → 0<k-r+w → (k-r+w)%8=2 → 0≤y)
  (bad:25*k+17*r-7*e-10*w-12*g+18*D+70*i-15*b-49*v-3*(g%16)+16*y<0):False:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=s
 have md:g%16≤8:=by clear * - gd;omega
 have rel:17*r+30*i<12*g+66+3*(g%16):=by linarith only[bad,k0,so,bi,iv,dl,hl,ii,eu]
 have eq:g=8:=by
  have hm:g<18:=by linarith only[rel,gr,md,ii]
  clear * - rel gr ii gd g8 hm
  have :g=8∨g=16:=by omega
  rcases this with rfl|rfl <;> omega
 subst g
 norm_num at rel bad
 have wr:16≤w+r:=by clear * - rel gr far ii;omega
 have rg:29*r+60*i<274:=by linarith only[bad,wr,so,bi,dl,hl,vn,eu]
 have rr:(r=8∨r=9)∧i=0:=by clear * - rg gr ii;omega
 obtain ⟨rr,iz⟩:=rr
 subst i
 have hs8:=hs rfl
 have lo:4≤k:=by clear * - wr rr so bn vn;omega
 have hi:k<10:=by linarith only[bad,so,bi,iv,dl,hl,gr,eu]
 have q:k-r+w=2∨k-r+w=4∨k-r+w=6∨k-r+w=8∨k-r+w=10∨k-r+w=12∨k-r+w=14∨k-r+w=16∨k-r+w=18:=by
  clear * - lo hi te so rr wr bn vn
  omega
 clear * - bad de dl hl hs8 rr wr ve so bi bn vn iv er en eu q
 rcases q with q|q|q|q|q|q|q|q|q <;> rcases rr with rfl|rfl <;>
  first | omega | (by_cases vv:v=1 <;> omega)

private theorem pu32_63 (s:AstraLog6430.Site i b v k r e w)
  (g8:8≤g) (gd:g%8=0) (kn:k=r-w) (lg:g-2*D≤r+i)
  (vr:v=1 → 2≤r) (nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n) (an:0≤a)
  (np:0<n) (hn:n-2≤y∧(4≤n → 3≤y))
  (bad:25*k+17*r-7*e-10*w-12*g+18*D+70*i-15*b-49*v-3*(g%16)+16*y<0):False:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=s
 have md:g%16≤8:=by clear * - gd;omega
 have rel:29*r+68*i+48*y<9*g+72+21*e+7*v:=by linarith only[bad,so,bi,kn,lg,md]
 have le:29*r+68*i+48*n<9*g+196:=by linarith only[rel,hn.1,ii,iv,eu]
 rcases nv with h|h
 ·linarith only[le,kn,so,an,h,ii,bn,vn,g8,np]
 have bound:17*r+56*i+15*g<196:=by linarith only[le,h]
 have gg:g=8:=by clear * - bound rn ii g8 gd;omega
 subst g
 have sm:r+i≤4:=by clear * - bound rn ii;omega
 have nr:3≤n:=by clear * - sm h;omega
 have vr':v≤r:=by clear * - vr iv ii vn rn;by_cases vv:v=1 <;> omega
 have er':e≤r:=by clear * - en eu er rn;omega
 by_cases hi:4≤n
 ·linarith only[rel,hn.2 hi,vr',er',rn,ii]
 have rx:r=4∧i=0:=by clear * - hi h sm bound ii rn;omega
 have ez:e=0:=by clear * - er en eu rx;omega
 linarith only[rel,ez,rx.1,hn.1,nr,ii,iv]

private theorem pu33_63 (s:AstraLog6430.Site i b v k r e w)
  (g8:8≤g) (gd:g%8=0) (wm:w=2*g+a-r) (an:0≤a)
  (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (ve:v=1 → e=1)
  (te:(k-r+w)%2=0) (dl: -1≤D) (de:D<0 → (k-r+w)%4=2)
  (hl: -2≤y) (h1:(k-r+w)%8=0 → -1≤y)
  (hs:g=8 → 0<k-r+w → (k-r+w)%8=2 → 0≤y)
  (bad:25*k+17*r-7*e-10*w-12*g+18*D+70*i-15*b-49*v-3*(g%16)+16*y<0):False:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=s
 have md:g%16≤8:=by clear * - gd;omega
 have rel:29*r-14*g+5*a-14*e+60*i+2*v<100+6*(g%16):=by linarith only[bad,so,wm,bi,dl,hl]
 have bound:48*g+190*a+395*i<1026+54*(g%16):=by linarith only[rel,wm,wp,vn,eu]
 have gg:g=8∨g=16∨g=24:=by
  have lim:g<31:=by linarith only[bound,md,ii,an]
  clear * - lim g8 gd
  omega
 rcases gg with rfl|rfl|rfl
 ·have rr:5≤r∧r≤9:=by clear * - wm wp rel eu en an iv ii vn;omega
  have hs8:=hs rfl
  obtain ⟨rl,rh⟩:=rr
  have wr:7≤w∧w≤15:=by clear * - rh an wm wp en iv vn;omega
  have lo:2≤k:=by clear * - wr so bn vn iv;omega
  have hi:k<12:=by
   norm_num at bad
   linarith only[bad,wr.2,rl,eu,bi,ii,iv,dl,hl]
  have q:k-r+w=0∨k-r+w=2∨k-r+w=4∨k-r+w=6∨k-r+w=8∨k-r+w=10∨k-r+w=12∨k-r+w=14∨k-r+w=16∨k-r+w=18∨k-r+w=20:=by
   clear * - lo hi wr te rl rh
   omega
  clear * - bad bi bn vn iv en eu er so wm an wv wp ve dl de hl h1 hs8 rl rh ii q
  rcases q with q|q|q|q|q|q|q|q|q|q|q <;>
   first | omega | (interval_cases r <;> first | omega | (by_cases iu:i=0 <;> by_cases vu:v=1 <;> omega))
 ·have rr:r=11∧i=0:=by clear * - bound rel wm wp an ii vn en eu;omega
  obtain ⟨r0,i0⟩:=rr
  subst r i
  have wr:21≤w∧w≤22:=by clear * - an wm wp en;omega
  have lo:11≤k:=by clear * - wr so vn bn;omega
  have hi:k<14:=by
   norm_num at bad
   linarith only[bad,wr.2,eu,bi,iv,dl,hl]
  have q:k-11+w=22∨k-11+w=24:=by clear * - lo hi wr te;omega
  clear * - bad bi bn vn iv en eu er so wm an wp ve dl de hl h1 q
  rcases q with q|q <;> by_cases vu:v=0 <;> omega
 ·have rr:(r=16∨r=17)∧i=0:=by clear * - bound rel wm wp an ii vn en eu;omega
  obtain ⟨rr,i0⟩:=rr
  subst i
  have wr:31≤w∧w≤33:=by clear * - rr an wm wp en;omega
  have lo:16≤k:=by clear * - wr so vn bn;omega
  have hi:k<19:=by
   have re:272≤17*r-7*e:=by clear * - rr er en eu;rcases rr with rfl|rfl <;> omega
   norm_num at bad
   linarith only[bad,wr.2,re,bi,iv,dl,hl]
  have q:k-r+w=30∨k-r+w=32∨k-r+w=34:=by clear * - lo hi wr te rr;omega
  clear * - bad bi bn vn iv en eu er so wm an wp ve dl de hl h1 rr q
  rcases q with q|q|q <;> rcases rr with rfl|rfl <;> by_cases vu:v=0 <;> omega
end
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma puh0 (st:Site i b v k r e w) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k)
  (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (hl : -2≤y)
  (tw : -((k-r+w+e)%4)≤y) (sep : -1≤d) :
  0≤11*k+11*r-5*e-3*w-10*g+6*d+25*i+3*b-26*v+4*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 grind -ring
lemma puh1 (st:Site i b v k r e w) (ge:4≤g) (dv16:g%16=0) (sep : -1≤d) (ve:v=1 → e=1)
  (gr:g≤r) (hl : -2≤y) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) :
  0≤11*k+11*r-5*e-3*w-10*g+6*d+25*i+3*b-26*v+4*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have g16:16≤g:=by omega
 by_contra! bad
 have lim:g=16∨g=32:=by omega
 rcases lim with rfl|rfl<;>omega
lemma puh2 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv16:g%16=0) (ve:v=1 → e=1)
  (vr:v=1 → 2≤r) (kn:k=r-w) (lg:g-d≤r+i)
  (tn:4*((e+a+2*g-w-r)/4)≤e+y∨4*((2*e+2*g-r-i+1)/8)≤e+y) (dn:0≤d) :
  0≤11*k+11*r-5*e-3*w-10*g+6*d+25*i+3*b-26*v+4*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have g16:16≤g:=by omega
 by_contra! bad
 have rr:r≤5:=by omega
 interval_cases r<;>first | omega | (by_cases hv:v=1<;>omega)
lemma puh3 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv16:g%16=0) (sep : -1≤d)
  (va:v=1 → a=1) (wm:w=2*g+a-r) (wp:5*w≤4*g+4*r-2*e+5*i+2) (hl : -2≤y)
  (tw : -((k-r+w+e)%4)≤y) (wv:w≤2*r+i-4*v) :
  0≤11*k+11*r-5*e-3*w-10*g+6*d+25*i+3*b-26*v+4*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have g16:16≤g:=by omega
 by_contra! bad
 have gz:g=16:=by omega
 subst g
 have lim:11≤r∧r≤12∧a≤1:=by omega
 obtain ⟨rlo,rhi,ahi⟩:=lim
 interval_cases r<;>interval_cases a<;>first | omega | (by_cases kn:k≤10<;>omega)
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
set_option maxHeartbeats 2000000 in
theorem fruh (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0≤24*k+25*r-11*e-6*w-23*g+14*D+59*i+4*b-59*v+9*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gdiv:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zdiv:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 have ge16:=Int.dvd_iff_emod_eq_zero.mp gdiv
 have ze16:=Int.dvd_iff_emod_eq_zero.mp zdiv
 simp only[pow_zero,one_mul,Bool.cond_true] at ord cs
 clear gd zd gdiv zdiv
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 have ere:e≤r:=by clear * - en eu er rn;omega
 have ia:i≤1:=by clear * - vn iv;omega
 have sep : -1≤D:=by clear * - lo;omega
 have tw : -((k-r+w+e)%4)≤y:=by clear * - t ord ze16;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·clear * - g0 wi zero z3 zl hl tw sep ii bi bn iv vn en eu er rn k0 so ere
  by_contra! bad
  have cut:i=0∧r≤2:=by
   clear * - bad g0 rn ere en eu sep so ii vn bi iv bn k0 wi zero zl hl
   omega
  obtain ⟨rfl,rr⟩:=cut
  have nonneg:0≤k+w:=by clear * - k0 zero;omega
  have cost:r=e → -(k+w)≤y:=by
   intro hr
   clear * - hr tw nonneg hl
   by_cases h:k+w=0
   ·omega
   by_cases h':k+w=1 <;> omega
  interval_cases r <;> first | omega | (by_cases hv:v=1<;>omega)
 have g16:16≤g:=by clear * - ge16 ge;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·clear * - g16 gr far so k0 iv vn ii bn eu sep hl
  rcases far with h|h <;> omega
 ·have hn:=near un
  have yn:n-3≤y:=by clear * - hn;omega
  clear * - hn yn nv0 an ii bi bn iv vn en eu er rn k0 so vr ve kn lg g16 ge16 ia
  by_contra! bad
  have rr:r≤5:=by
   clear * - bad yn nv0 an ii bn iv vn eu rn k0 so kn lg g16
   rcases nv0 with h|h <;> omega
  have half:2*g-r-i≤2*n:=by
   clear * - nv0 an kn k0 rr ia g16
   rcases nv0 with h|h <;> omega
  have discount:g-4≤e+y:=by clear * - hn ge16 half en rr ia;omega
  have small:r+i≤2*e+1 → g≤e+y:=by clear * - hn ge16 half;omega
  clear * - bad rn rr kn lg discount small ii bi bn vn iv en eu er k0 so vr ve
  interval_cases r <;> first | omega | (by_cases hv:v=1 <;> omega)
 ·clear * - an g16 ge16 ia eu en er ere ii rn iv vn bn bi so wm wv wp sep hl tw va ve
  by_contra! bad
  have gg:g=16∧i=0:=by
   clear * - bad an ge16 g16 ia eu en ere ii rn iv vn bn bi so wm wv wp sep hl
   omega
  obtain ⟨rfl,rfl⟩:=gg
  have rr:11≤r∧r≤12:=by omega
  obtain ⟨rl,rh⟩:=rr
  interval_cases r <;> first | omega | (by_cases hv:v=1<;>omega)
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
  0≤55*k+53*r-21*e-36*w-28*g+13*d+182*i-41*b-125*v+2*(a-a%2)+9*(g-g%16)+40*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 grind -ring
lemma pu31 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (wf:w≤r+i∨w=2*g+a-r) (gr:g≤r) (wc:w≤2*r+i) (zz:z=0)
  (ord:2*u=z+k-r+w) (hl : -2≤y) (hs:g=8 → 0<u → u%4=1 → 0≤y) (ve:v=1 → e=1) (h1:u%4=0 → -1≤y) :
  0≤55*k+53*r-21*e-36*w-28*g+13*d+182*i-41*b-125*v+2*(a-a%2)+9*(g-g%16)+40*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have g8:8≤g:=by omega
 have cg:g%16≤8:=by omega
 have lb:=dl.1
 by_contra! bad
 have gz:g=8:=by
  clear * - bad g8 cg dv8 az lb an eu en ii iv bi bn vn so rn gr wf wc hl;omega
 subst g
 have rhi:r≤9:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn gr wf wc hl;omega
 subst z
 have ub:0≤u∧u≤12:=by omega
 obtain ⟨ulo,uhi⟩:=ub
 interval_cases r<;>interval_cases u<;>omega
lemma pu32 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0) (kn:k=r-w)
  (lg:g-d≤r+i) (nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n) (hn:n-2≤y∧(4≤n → 3≤y)) (dn:0≤d) (np:0<n) (vr:v=1 → 2≤r) (ve:v=1 → e=1) :
  0≤55*k+53*r-21*e-36*w-28*g+13*d+182*i-41*b-125*v+2*(a-a%2)+9*(g-g%16)+40*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have g8:8≤g:=by omega
 have cg:g%16≤8:=by omega
 by_contra! bad
 have lim:g=8∧r≤2:=by omega
 obtain ⟨rfl,rhi⟩:=lim
 have nn:4≤n:=by omega
 have yy:=hn.2 nn
 interval_cases r<;>first | omega | (by_cases hv:v=1<;>omega)
lemma pu33 (st:Site i b v k r e w) (an:0≤a) (ge:4≤g) (dv8:g%8=0)
  (dl : -2≤d ∧ -((k-r+w)%4)≤d) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) (zz:z=0) (ord:2*u=z+k-r+w) (hl : -2≤y)
  (h1:u%4=0 → -1≤y) (hs:g=8 → 0<u → u%4=1 → 0≤y) (va:v=1 → a=1) (ve:v=1 → e=1) :
  0≤55*k+53*r-21*e-36*w-28*g+13*d+182*i-41*b-125*v+2*(a-a%2)+9*(g-g%16)+40*y:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have g8:8≤g:=by omega
 have cg:g%16≤8:=by omega
 have lb:=dl.1
 by_contra! bad
 have ms:g=8∨g=16∨g=24∨g=32:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp hl g8 dv8 cg;omega
 have vu:v≤1:=by omega
 subst z
 rcases ms with rfl|rfl|rfl|rfl
 ·have rr:5≤r∧r≤8∧a≤6:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp hl;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>first | omega | (interval_cases v<;>first | omega | (by_cases uu:u≤4<;>first | omega | (by_cases h5:u≤5<;>omega)))))
 ·have rr:10≤r∧r≤13∧a≤4:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp hl;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:15≤r∧r≤17∧a≤3:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp hl;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:21≤r∧r≤22∧a≤1:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp hl;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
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
  0≤25*k+17*r-7*e-10*w-15*g+9*(2*D)+70*i-15*b-49*v+1*(a-a%2)+3*(g-g%16)+16*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 simp only[pow_one] at ord cs
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have zm:z%8=0:=Int.dvd_iff_emod_eq_zero.mp zd
 have te:(k-r+w)%2=0:=by clear * - zm ord;omega
 have dl: -1≤D:=by clear * - lo;omega
 have de:D<0 → (k-r+w)%4=2:=by clear * - zm ord lo;omega
 obtain ⟨hl,h0z,h1,hs,hnu,h3⟩:=hp
 have hh:(k-r+w)%8=0 → -1≤y:=by
  intro eq
  apply h1
  clear * - ord zm eq
  omega
 have sp:g=8 → 0<k-r+w → (k-r+w)%8=2 → 0≤y:=by
  intro ge pos eq
  apply hs ge
  ·clear * - ord pos zn;omega
  ·clear * - ord zm eq;omega
 have ha:0≤a-a%2:=by clear * - an;omega
 by_contra! bad
 have reduced:25*k+17*r-7*e-10*w-12*g+18*D+70*i-15*b-49*v-3*(g%16)+16*y<0:=by
  linarith only[bad,ha]
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0:k-r+w=0 → 0≤y:=by
   intro eq
   apply h0z g0
   clear * - ord zm eq
   omega
  have hm:k-r+w= -2 → -1≤y:=by
   intro eq
   apply h3 g0
   ·clear * - ord zn eq;omega
   ·clear * - ord zm eq;omega
  subst g
  norm_num at reduced
  exact pu30_63 st wi zero z3 te dl de hl h0 hm reduced
 have g8:8≤g:=by clear * - dv8 ge;omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pu31_63 st g8 dv8 gr far ve te dl de hl sp reduced
 ·have nv:a+2*g-w-r≤2*n∨2*g-r-i≤4*n:=by clear * - nv0;omega
  exact pu32_63 st g8 dv8 kn lg vr nv an np (hnu un np) reduced
 exact pu33_63 st g8 dv8 wm an wv wp ve te dl de hl hh sp reduced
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
