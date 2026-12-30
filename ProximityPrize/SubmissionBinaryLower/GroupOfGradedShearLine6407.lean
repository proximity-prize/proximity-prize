import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uACu
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable def GB4 {A:Type*} [CommRing A] (P:Wa A):ℕ:=
 (Polynomial.Bivariate.swap P).natDegree
private theorem FlK {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem SeS {A:Type*} [CommRing A] (P:Wa A) (d:ℕ):
  GB4 P<=d↔∀ k,(P.coeff k).natDegree<=d:=by
 constructor
 .intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[<-FlK P j k]
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
 .intro h
  unfold GB4
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[FlK,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.uACu
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
open Polynomial ubi uACu uby
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
theorem SK1 {ι:Type*} (s:Finset ι) (p:ι->PP R) (d:ℕ)
  (h:∀ i∈s,Homogeneous d (p i)):Homogeneous d (∑ i∈s,p i):=by
 intro k j ne
 simp only[finsetSum_coeff]
 exact Finset.sum_eq_zero fun i hi=>h i hi k j ne
theorem F9K (a:R) (k j:ℕ):
  Homogeneous (k+j) (monomial k (monomial j a)):=by
 intro l i ne
 by_cases h:k=l
 .subst l
  have e:j≠i:=by omega
  simp[coeff_monomial,Finsupp.single_apply,e]
 .simp[coeff_monomial,Finsupp.single_apply,h]
theorem Jor {p:PP R} {d:ℕ} (h:Homogeneous d p) (n:ℕ):
  Homogeneous (n*d) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  simpa only [monomial_zero_left,C_1,Nat.zero_add] using F9K (1:R) 0 0
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact u7S ih h
noncomputable def shift (r:R):(PP R)→+*(PP R):=
 (taylorAlgHom (C r*X)).toRingHom
theorem IBx {p:PP R} {d:ℕ} (hp:Homogeneous d p) (r:R):
  Homogeneous d (shift r p):=by
 have K3:homogenize d (CRt p)=p:=
  Mvz (IBw _ _) hp (Mvy _ _ (Mvx hp))
 have lx:Homogeneous 1 ((X:PP R)+C (C r*X)):=by
  intro k j ne
  have ACX:=F9K (1:R) 1 0 k j
  have AM1:=F9K r 0 1 k j ne
  have AdM:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp[monomial_one_one_eq_X]
  have Af5:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp[<-C_mul_X_pow_eq_monomial]
  rw[AdM] at ACX
  rw[Af5] at AM1
  rw[coeff_add,coeff_add,ACX (by omega),AM1,add_zero]
 rw[<-K3]
 unfold homogenize
 rw[map_sum]
 apply SK1
 intro k hk
 have kh:k<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 have ee:shift r (monomial k (monomial (d-k) ((CRt p).coeff k)))=
   C (monomial (d-k) ((CRt p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp[shift,<-C_mul_X_pow_eq_monomial]
 rw[ee]
 have h₀:Homogeneous (d-k) (C (monomial (d-k) ((CRt p).coeff k)):PP R):=by
  simpa only [zero_add,monomial_zero_left] using F9K ((CRt p).coeff k) 0 (d-k)
 have ACX:Homogeneous k (((X:PP R)+C (C r*X))^k):=by
  simpa only [Nat.mul_one] using Jor lx k
 simpa only [Nat.sub_add_cancel kh] using u7S h₀ ACX
theorem Mv1 (r:R) (p:PP R):CRt (shift r p)=taylor r (CRt p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw[map_comp]
 simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem M07 {R:Type*} [CommRing R] {p:PP R} {d J:ℕ}
  (h:Homogeneous d p):
  (∀ k,(p.coeff k).natDegree<=J)↔(X:R[X])^(d-J)∣CRt p:=by
 rw[X_pow_dvd_iff]
 constructor
 .intro bound k hk
  rw[F9g h,if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  have le:=bound k
  omega
 .intro bound k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e:k+j=d
  .have z:=bound k (by omega)
   rw[F9g h,if_pos (by omega),show d-k=j by omega] at z
   exact z
  .exact h k j e
end Field
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
open Polynomial ubi ubw uACu uby
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
noncomputable def line (a b:R):R[X]:=C a*X+C b
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def baseChange:(PP R)→+*(PP F):=
 mapRingHom (mapRingHom (algebraMap R F))
theorem IBv {p:PP R} {d:ℕ} (h:Homogeneous d p):
  Homogeneous d (baseChange (F:=F) p):=by
 intro k j ne
 simp only[baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]
theorem Mvw (p:PP R):
  CRt (baseChange (F:=F) p)=(CRt p).map (algebraMap R F):=by
 ext k
 simp[CRt,baseChange,coeff_map,eval_map,eval_map_apply]
theorem M2Y {a b:R} (an:a≠0) (hab:(line a b).IsPrimitive)
  (P:R[X]) (ell:ℕ):
  line a b^ell∣P↔
   (X:F[X])^ell∣taylor (loc b/loc a) (P.map loc):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have ae:(loc a:F)≠0:=fun h=>an ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have prim:(line a b^ell).IsPrimitive:=by
  induction ell with
  | zero=>simpa only [pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=>rw[pow_succ];exact ih.mul hab
 rw[prim.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
 let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (loc b/loc a)
 have AT3:e ((line a b).map loc)=C (loc a)*X:=by
  change taylor (loc b/loc a) ((line a b).map loc)=_
  simp only[line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw[mul_add,<-C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,<-map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^ell∣e (P.map loc)
 have ee:=map_dvd_iff (a:=((line a b).map loc)^ell) (b:=P.map loc) e
 rw[<-ee,map_pow]
 change e ((line a b).map loc)^ell∣_↔_
 rw[AT3,mul_pow]
 rw[mul_comm]
 exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd
noncomputable def BAs (a b:R):PP R:=
 C (C a)*X+C (C b*X)
theorem Mrx (a b:R):Homogeneous 1 (BAs a b):=by
 have e:BAs a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp[BAs,<-C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw[e]
 intro k j h
 rw[coeff_add,coeff_add,F9K a 1 0 k j (by omega),
  F9K b 0 1 k j (by omega),add_zero]
theorem Mv0 (a b:R):CRt (BAs a b)=line a b:=by
 simp[BAs,CRt,line]
theorem LHW {a b:R} (an:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp[line]))
 .apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
theorem SAR {a b:R} (an:a≠0) (ab:(line a b).IsPrimitive)
  {P:PP R} (d J:ℕ) (H:Homogeneous d P)
  (Kw:∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree<=J):
  ∃ Q:PP R,Homogeneous (d-(d-J)) Q/\
   P=BAs a b^(d-J)*Q:=by
 let ell:=d-J
 let r:=algebraMap R F b/algebraMap R F a
 have dv:=(M07 (IBx (IBv (F:=F) H) r)).mp Kw
 rw[Mv1,Mvw] at dv
 obtain ⟨q,e⟩:=(M2Y (F:=F) an ab (CRt P) ell).mpr dv
 have qd:q.natDegree<=d-ell:=by
  by_cases qn:q=0
  .rw[qn,natDegree_zero]
   exact Nat.zero_le _
  have ne:line a b≠0:=by
   intro z
   have h:=LHW (b:=b) an
   rw[z,natDegree_zero] at h
   contradiction
  have bnd:=Mvx H
  rw[e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,LHW an,mul_one] at bnd
  omega
 let Q:=homogenize (d-ell) q
 have hQ:Homogeneous (d-ell) Q:=IBw _ _
 refine ⟨Q,hQ,?_⟩
 apply Mvz H
 .have hN:=u7S (Jor (Mrx a b) ell) hQ
  simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell<=d from Nat.sub_le d J)] using hN
 .rw[map_mul,map_pow,Mv0]
  change CRt P=line a b^ell*CRt (homogenize (d-ell) q)
  rw[Mvy _ _ qd,e]
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {A:Type*} [CommRing A] [IsDomain A] [CharP A 2]
theorem M4x (p:A[X]):p.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with even | odd
 .have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 .have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
theorem Mxy [IsGCDMonoid A[X]] (a:A[X]) (an:a≠0):
  ∃ g d:A[X],g≠0/\d≠0/\g.derivative=0/\a=g*d/\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative
 obtain ⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative
 change a=g*d at ad
 change a.derivative=g*e at ae
 have gn:g≠0:=fun z=>an (by rw[ad,z,zero_mul])
 have dn:d≠0:=fun z=>an (by rw[ad,z,mul_zero])
 have gd:g∣g.derivative*d:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,ae] at h
  have hh:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have ge:g∣g.derivative*e:=by
  have h:=congrArg derivative ae
  rw[M4x,derivative_mul] at h
  have hh:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
 have rel:g∣g.derivative:=by
  have h:=(dvd_gcd gd ge).trans (gcd_mul_left' g.derivative d e).dvd
  exact (ude.dvd_mul_right).mp h
 have zg:g.derivative=0:=by
  by_cases h:g.natDegree=0
  .exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd rel nz)
 have de:d.derivative=e:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,zg,zero_mul,zero_add,ae] at h
  exact mul_left_cancel₀ gn h.symm
 refine ⟨g,d,gn,dn,zg,ad,by rwa [de],?_⟩
 rw[de,isPrimitive_iff_isUnit_of_C_dvd]
 intro q hq
 obtain ⟨f,hf⟩:=hq
 have all (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw[hf,coeff_C_mul]⟩
 have he:q∣e:=by simpa [line,coeff_mul_X] using all 0
 have hd:q∣d:=by simpa [line,coeff_mul_X] using all 1
 exact isUnit_of_dvd_unit (dvd_gcd hd he) ude
example (K:Type*) [Field K] [CharP K 2] (a:K[X][X]) (an:a≠0):
  ∃ g d:K[X][X],g≠0/\d≠0/\g.derivative=0/\a=g*d/\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=
 Mxy a an
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucK
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => Wa (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
noncomputable def AND (a:R):ℕ:=UT 0 (C (C a):CP)
theorem uur (a:R) (h:ℕ):
  AND a<=h↔∀ i,(a.coeff i).natDegree<=h:=by
 rw[AND,ujW]
 constructor
 .intro h i
  by_cases z:a.coeff i=0
  .simp[z]
  .simpa using h 0 0 i (by simpa using z)
 .intro h k j i non
  by_cases k0:k=0
  .subst k
   by_cases j0:j=0
   .subst j
    simpa using h i
   .simp[coeff_C,j0] at non
  .simp[coeff_C,k0] at non
theorem IDb {a b:R} (an:a≠0) (bn:b≠0):
  AND (a*b)=AND a+AND b:=by
 unfold AND
 rw[map_mul,map_mul,Ep9 _ (C_ne_zero.mpr (C_ne_zero.mpr an)) (C_ne_zero.mpr (C_ne_zero.mpr bn))]
theorem Sks (a:R):AND a.derivative<=AND a:=by
 apply (uur _ _).mpr
 intro i
 rw[coeff_derivative]
 have n:((i:K[X])+1).natDegree=0:=by rw[<-Nat.cast_succ,<-C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw[n,add_zero];exact (uur _ _).mp le_rfl (i+1))
theorem u2L (a b:R) (k j:ℕ):
  ((BAs a b).coeff k).coeff j=
   if k=1/\j=0 then a else if k=0/\j=1 then b else 0:=by
 unfold BAs
 simp only[coeff_add,coeff_C_mul_X,coeff_C]
 split_ifs<;>simp_all [coeff_C,coeff_C_mul_X,coeff_X]<;>(intro eq;omega)
theorem G2x {a b:R} (an:a≠0):(BAs a b).natDegree=1:=by
 apply Nat.le_antisymm
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw[u2L,coeff_zero]
  split_ifs with h h'
  .omega
  .omega
  .rfl
 .apply le_natDegree_of_ne_zero
  intro z
  have t:=u2L a b 1 0
  rw[z,coeff_zero] at t
  exact an (by simpa using t.symm)
theorem Mp8 (w:ℕ) (hw:1<=w) {a:R} (an:a≠0):
  AAE w (BAs a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 .apply (ug4 _ _ _).mpr
  intro k j i nz
  rw[u2L] at nz
  split_ifs at nz with h h'
  .rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero nz
   omega
  .rcases h' with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a)
   have h0:a.natDegree≠0:=fun hz=>nz (by rw[derivative_of_natDegree_zero hz,coeff_zero])
   omega
  .simp at nz
 .have c:(((BAs a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw[u2L]
   simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr an
  have h:=(ug4 w _ _).mp le_rfl 1 0 a.natDegree c
  omega
theorem Mp7 (q:ℕ) {a:R} (an:a≠0):
  UT q (BAs a a.derivative)=q+AND a:=by
 apply Nat.le_antisymm
 .apply (ujW _ _ _).mpr
  intro k j i nz
  rw[u2L] at nz ⊢
  split_ifs at nz ⊢ with h h'
  .rcases h with ⟨rfl,rfl⟩
   have v:=(uur a _).mp le_rfl i
   omega
  .rcases h' with ⟨rfl,rfl⟩
   have v:=(uur _ _).mp (Sks a) i
   omega
  .simp at nz
 .have h:AND a<=UT q (BAs a a.derivative)-q:=by
   apply (uur _ _).mpr
   intro i
   by_cases z:a.coeff i=0
   .simp[z]
   .have v:=(ujW q _ _).mp le_rfl 1 0 i
     (show (((BAs a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [u2L] using z)
    simpa [u2L] using (Nat.le_sub_of_add_le (by simpa [u2L] using v))
  have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have K4:=(ujW q _ _).mp le_rfl 1 0 a.natDegree
   (show (((BAs a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [u2L] using z)
  simp only[Nat.zero_add,Nat.mul_one] at K4
  omega
private theorem K2 (p:R):
  ADM (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rcases k with _|(_|k)<;>rcases j with _|j<;>
  simp[uhv,ATa,coeff_C,Finsupp.single_apply]
theorem Mp5 (a:R):ADM (BAs a a.derivative)=0:=by
 have eq:BAs a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp[BAs,cR,cY,C_mul]
 rw[eq,u37,urS,urS,K2,K2,
  M4x,JlZ,Mv8]
 simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
  (CharTwo.add_self_eq_zero (C (C a.derivative)*cR:CP))
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.u9N
open Polynomial ubi ubw ucz
open udC ukL
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def I7c (x:K) (y:K[X]) (z:K) (P:K[X]):
  AHu (Polynomial K)→+*K[X]:=
 (Boz x (y.eval z) P).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z))))
theorem IBT {w W s:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X]) (fc:UK w W s->K[X]):
  I7c x y z P (localized x y fc)=
   ABm (ZG (∑ e,cC (fc e)*ucS e.1) z) P:=by
 have hZ:∀ f g:Wa (Polynomial K),ZG (f*g) z=ZG f z*ZG g z:=by
  intro f g;unfold ZG;rw[Polynomial.map_mul]
 rw[show ZG (∑ e:UK w W s,cC (fc e)*ucS e.1) z=
    ∑ e:UK w W s,ZG (cC (fc e)*ucS e.1) z by
    unfold ZG;rw[Polynomial.map_sum],u4J]
 unfold localized
 rw[map_sum];apply Finset.sum_congr rfl;intro e _
 change Boz x (y.eval z) P (Axa _ z)=_
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  hZ,utc,utd,upN,u4I]
theorem GBT {w WF W s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:UK w WF d->K[X]) (gc:UK w W s->K[X]) (h b:ℕ) (L:AEG K)
  (hF:(localized x y fc).coeff 0=(Polynomial.X:AEG K)^h*L)
  (rows:BW5 (localized x y fc) ((Polynomial.X:AEG K)^h) L b (localized x y gc))
  (onF:ABm (ZG (∑ e,cC (fc e)*ucS e.1) z) P=0)
  (AUr:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b)∣ABm (ZG (∑ e,cC (gc e)*ucS e.1) z) P:=by
 let ev:=I7c x y z P
 have hw:ev Ahq=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change Boz x (y.eval z) P (Axa Ahq z)=_
  rw[Mxl,Jlq]
 have he:ev (Polynomial.X:(AEG K)[X])=(Polynomial.X-C x)^2:=by
  change Boz x (y.eval z) P (Axa AkW z)=_
  rw[Mxk,Jlp]
 have CRy:IsCoprime ((Polynomial.X:K[X])-C x) (ev Ahq):=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hd
  have hz:=dvd_iff_isRoot.mp hd
  change (ev Ahq).eval x=0 at hz
  rw[hw] at hz
  exact AUr (by simpa [sub_eq_zero] using hz)
 have BUH:ev (C ((Polynomial.X:AEG K)^h))=(ev Ahq)^h:=by
  calc
   _=ev ((C (Polynomial.X:AEG K))^h):=congrArg ev (map_pow _ _ _)
   _=_:=map_pow ev _ _
 rw[<-IBT x y z P gc]
 exact On3 ev _ _ _ ((Polynomial.X:AEG K)^h) L hF b rows
  ((IBT x y z P fc).trans onF) he (BUH ▸ CRy.pow_right)
end ProximityPrize.SubmissionBinaryLower.u9N
namespace ProximityPrize.SubmissionBinaryLower.urK
open Polynomial ubi ubw ucq ucz
open u9N ul7 BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
theorem uzR (w W:ℕ) (G:Wa (Polynomial K)) (hw:AAE w G<=W) (z:K):
  AAE w (ZG G z)<=W:=by
 rw[ug4] at hw ⊢
 intro k j i hn
 apply hw k j i
 intro h
 apply hn
 simp[ZG,coeff_map,h]
theorem A6W {w W WF s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:UK w WF d->K[X]) (gc:UK w W s->K[X]) (V:AHu (Polynomial K))
  (m:ℕ) (hc:AHM (localized x y gc-localized x y fc*V) m)
  (onF:ABm (ZG (∑ e,cC (fc e)*ucS e.1) z) P=0) (SP:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m)∣ABm (ZG (∑ e,cC (gc e)*ucS e.1) z) P:=by
 have h:=G3o x (y.eval z) P SP (u9B hc z)
 change (Polynomial.X-C x)^(2*m)∣I7c x y z P (localized x y gc-localized x y fc*V) at h
 rwa [map_sub,map_mul,IBT,IBT,onF,zero_mul,sub_zero] at h
end ProximityPrize.SubmissionBinaryLower.urK
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
open ul7 ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
theorem HC1 (x:I↪K) (Q:K[X]) (n:I->ℕ)
  (root:∀ i,(X-C (x i))^(n i)∣Q) (load:Q.natDegree<∑ i,n i):Q=0:=by
 have dv:(∏ i:I,(X-C (x i))^(n i))∣Q:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ ne
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e=>ne (x.injective e))))
  .exact fun i _=>root i
 by_contra q
 have d:=natDegree_le_of_dvd dv q
 rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at d
 omega
