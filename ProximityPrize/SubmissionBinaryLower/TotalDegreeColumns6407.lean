import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import Mathlib.Algebra.BigOperators.Intervals
set_option Elab.async false
set_option linter.all false
section _Merged_GroupOfGradedShearLine6407
section
namespace ProximityPrize.SubmissionBinaryLower.uACu
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable def ydeg {A:Type*} [CommRing A](P:ContactPoly A):ℕ:=
 (Polynomial.Bivariate.swap P).natDegree
private lemma swap_coeff {R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial];simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma uD11 {A:Type*} [CommRing A](P:ContactPoly A)(d:ℕ):
  ydeg P<= d↔∀ k,(P.coeff k).natDegree<= d:=by
 constructor
 .intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;rw[<-swap_coeff P j k];rw[coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
 .intro h
  unfold ydeg;apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;apply Polynomial.ext;intro k;rw[swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]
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
lemma uCN3 {ι:Type*}(s:Finset ι)(p:ι-> PP R)(d:ℕ)(h: ∀ i∈s,Homogeneous d (p i)):Homogeneous d (∑ i∈s,p i):=by
 intro k j ne;simp only[finsetSum_coeff];exact Finset.sum_eq_zero fun i hi=> h i hi k j ne
lemma uAA0 (a:R)(k j:ℕ):
  Homogeneous (k+j) (monomial k (monomial j a)):=by
 intro l i ne
 by_cases h:k=l
 .subst l
  have e:j≠i:=by omega
  simp[coeff_monomial,Finsupp.single_apply,e]
 .simp[coeff_monomial,Finsupp.single_apply,h]
lemma uAhI {p:PP R} {d:ℕ}(h:Homogeneous d p)(n:ℕ):
  Homogeneous (n*d) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul];simpa only [monomial_zero_left,C_1,Nat.zero_add] using uAA0 (1:R) 0 0
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul];exact u7S ih h
noncomputable def shift (r:R):(PP R)→+*(PP R):=
 (taylorAlgHom (C r*X)).toRingHom
lemma uAUP {p:PP R} {d:ℕ}(c:Homogeneous d p)(r:R):
  Homogeneous d (shift r p):=by
 have e:homogenize d (dehom p)=p:=
  uAs5 (uAUO _ _) c (uAs4 _ _ (uAs3 c))
 have m:Homogeneous 1 ((X:PP R)+C (C r*X)):=by
  intro k j ne;have a:=uAA0 (1:R) 1 0 k j;have b:=uAA0 r 0 1 k j ne;have f:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp[monomial_one_one_eq_X]
  have g:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp[<-C_mul_X_pow_eq_monomial]
  rw[f] at a;rw[g] at b;rw[coeff_add,coeff_add,a (by omega),b,add_zero]
 rw[<-e];unfold homogenize;rw[map_sum];apply uCN3;intro k hk;have l:k<= d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 have i:shift r (monomial k (monomial (d-k) ((dehom p).coeff k)))=
   C (monomial (d-k) ((dehom p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp[shift,<-C_mul_X_pow_eq_monomial]
 rw[i]
 have h:Homogeneous (d-k) (C (monomial (d-k) ((dehom p).coeff k)):PP R):=by
  simpa only [zero_add,monomial_zero_left] using uAA0 ((dehom p).coeff k) 0 (d-k)
 have a:Homogeneous k (((X:PP R)+C (C r*X))^k):=by
  simpa only [Nat.mul_one] using uAhI m k
 simpa only [Nat.sub_add_cancel l] using u7S h a
lemma uAs7 (r:R)(p:PP R):dehom (shift r p)=taylor r (dehom p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw[map_comp];simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
lemma uAz0 {R:Type*} [CommRing R] {p:PP R} {d J:ℕ}(h:Homogeneous d p):
  (∀ k,(p.coeff k).natDegree<= J)↔(X:R[X])^(d-J)∣dehom p:=by
 rw[X_pow_dvd_iff];constructor
 .intro bound k hk
  rw[uAAc h,if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt;have a:=bound k;omega
 .intro bound k
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
  by_cases e:k+j=d
  .have z:=bound k (by omega)
   rw[uAAc h,if_pos (by omega),show d-k=j by omega] at z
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
lemma uAUN {p:PP R} {d:ℕ}(h:Homogeneous d p):
  Homogeneous d (baseChange (F:=F) p):=by
 intro k j ne;simp only[baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]
lemma uAs2 (p:PP R):
  dehom (baseChange (F:=F) p)=(dehom p).map (algebraMap R F):=by
 ext k;simp[dehom,baseChange,coeff_map,eval_map,eval_map_apply]
lemma uBCJ {a b:R}(j:a≠0)(i:(line a b).IsPrimitive)(P:R[X])(c:ℕ):
  line a b^c∣P ↔
   (X:F[X])^c∣taylor (loc b/loc a) (P.map loc):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have d:(loc a:F)≠0:=fun h=> j ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have g:(line a b^c).IsPrimitive:=by
  induction c with
  | zero=> simpa only [pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=> rw[pow_succ];exact ih.mul i
 rw[g.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow];let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (loc b/loc a)
 have f:e ((line a b).map loc)=C (loc a)*X:=by
  change taylor (loc b/loc a) ((line a b).map loc)=_
  simp only[line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw[mul_add,<-C_mul,mul_div_cancel₀ (loc b) d,add_assoc,<-map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^c∣e (P.map loc);have k:=map_dvd_iff (a:=((line a b).map loc)^c) (b:=P.map loc) e;rw[<-k,map_pow];change e ((line a b).map loc)^c∣_↔_;rw[f,mul_pow];rw[mul_comm];exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr d)).pow c).mul_right_dvd
noncomputable def nativeLinear (a b:R):PP R:=
 C (C a)*X+C (C b*X)
lemma uA9W (a b:R):Homogeneous 1 (nativeLinear a b):=by
 have e:nativeLinear a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp[nativeLinear,<-C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw[e];intro k j h
 rw[coeff_add,coeff_add,uAA0 a 1 0 k j (by omega),
  uAA0 b 0 1 k j (by omega),add_zero]
lemma uAs6 (a b:R):dehom (nativeLinear a b)=line a b:=by simp[nativeLinear,dehom,line]
lemma line_slope {a b:R}(c:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp[line]))
 .apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
lemma uC99 {a b:R}(f:a≠0)(m:(line a b).IsPrimitive)
  {P:PP R}(d J:ℕ)(H:Homogeneous d P)(cap: ∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree<= J):
  ∃ Q:PP R,Homogeneous (d-(d-J)) Q /\
   P=nativeLinear a b^(d-J)*Q:=by
 let c:=d-J;let r:=algebraMap R F b/algebraMap R F a;have g:=(uAz0 (uAUP (uAUN (F:=F) H) r)).mp cap;rw[uAs7,uAs2] at g;obtain ⟨q,e⟩:=(uBCJ (F:=F) f m (dehom P) c).mpr g
 have o:q.natDegree<= d-c:=by
  by_cases j:q=0
  .rw[j,natDegree_zero]
   exact Nat.zero_le _
  have ne:line a b≠0:=by
   intro z;have h:=line_slope (b:=b) f;rw[z,natDegree_zero] at h;contradiction
  have l:=uAs3 H;rw[e,natDegree_mul (pow_ne_zero _ ne) j,natDegree_pow,line_slope f,mul_one] at l;omega
 let Q:=homogenize (d-c) q;have i:Homogeneous (d-c) Q:=uAUO _ _;refine ⟨Q,i,?_⟩;apply uAs5 H
 .have n:=u7S (uAhI (uA9W a b) c) i
  simpa only [Nat.mul_one,Nat.add_sub_of_le (show c<= d from Nat.sub_le d J)] using n
 .rw[map_mul,map_pow,uAs6]
  change dehom P=line a b^c*dehom (homogenize (d-c) q);rw[uAs4 _ _ o,e]
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {A:Type*} [CommRing A] [IsDomain A] [CharP A 2]
lemma uBFe (p:A[X]):p.derivative.derivative=0:=by
 ext n;rw[coeff_derivative,coeff_derivative,coeff_zero];rcases Nat.mod_two_eq_zero_or_one n with even | odd
 .have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h;simp[h]
 .have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h;simp[h]
lemma uAuf [IsGCDMonoid A[X]](a:A[X])(i:a≠0):
  ∃ g d:A[X],g≠0/\d≠0/\g.derivative=0/\a=g*d /\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative;obtain ⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative;change a=g*d at ad;change a.derivative=g*e at ae;have j:g≠0:=fun z=> i (by rw[ad,z,zero_mul])
 have l:d≠0:=fun z=> i (by rw[ad,z,mul_zero])
 have m:g∣g.derivative*d:=by
  have h:=congrArg derivative ad;rw[derivative_mul,ae] at h;have b:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm;rw[b];exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have ge:g∣g.derivative*e:=by
  have h:=congrArg derivative ae;rw[uBFe,derivative_mul] at h;have b:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm;rw[b];exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
 have k:g∣g.derivative:=by
  have h:=(dvd_gcd m ge).trans (gcd_mul_left' g.derivative d e).dvd;exact (ude.dvd_mul_right).mp h
 have zg:g.derivative=0:=by
  by_cases h:g.natDegree=0
  .exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd k nz)
 have de:d.derivative=e:=by
  have h:=congrArg derivative ad;rw[derivative_mul,zg,zero_mul,zero_add,ae] at h;exact mul_left_cancel₀ j h.symm
 refine ⟨g,d,j,l,zg,ad,by rwa [de],?_⟩
 rw[de,isPrimitive_iff_isUnit_of_C_dvd];intro q hq;obtain ⟨f,hf⟩:=hq;have c (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw[hf,coeff_C_mul]⟩
 have he:q∣e:=by simpa [line,coeff_mul_X] using c 0
 have o:q∣d:=by simpa [line,coeff_mul_X] using c 1
 exact isUnit_of_dvd_unit (dvd_gcd o he) ude
example (K:Type*) [Field K] [CharP K 2](a:K[X][X])(an:a≠0):
  ∃ g d:K[X][X],g≠0/\d≠0/\g.derivative=0/\a=g*d /\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=
 uAuf a an
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucK
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
noncomputable def seedDegree (a:R):ℕ:=mixed 0 (C (C a):CP)
lemma uur (a:R)(h:ℕ):
  seedDegree a<= h↔∀ i,(a.coeff i).natDegree<= h:=by
 rw[seedDegree,ujW];constructor
 .intro h i
  by_cases z:a.coeff i=0
  .simp[z]
  .simpa using h 0 0 i (by simpa using z)
 .intro h k j i non
  by_cases c:k=0
  .subst k
   by_cases b:j=0
   .subst j
    simpa using h i
   .simp[coeff_C,b] at non
  .simp[coeff_C,c] at non
lemma uAWx {a b:R}(c:a≠0)(d:b≠0):
  seedDegree (a*b)=seedDegree a+seedDegree b:=by
 unfold seedDegree;rw[map_mul,map_mul,mixed_mul _ (C_ne_zero.mpr (C_ne_zero.mpr c)) (C_ne_zero.mpr (C_ne_zero.mpr d))]
lemma uDKj (a:R):seedDegree a.derivative<= seedDegree a:=by
 apply (uur _ _).mpr;intro i;rw[coeff_derivative];have n:((i:K[X])+1).natDegree=0:=by rw[<-Nat.cast_succ,<-C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw[n,add_zero];exact (uur _ _).mp le_rfl (i+1))
lemma u2L (a b:R)(k j:ℕ):
  ((nativeLinear a b).coeff k).coeff j =
   if k=1/\j=0 then a else if k=0/\j=1 then b else 0:=by
 unfold nativeLinear;simp only[coeff_add,coeff_C_mul_X,coeff_C];split_ifs<;>simp_all [coeff_C,coeff_C_mul_X,coeff_X]<;>(intro c;omega)
lemma uAGA {a b:R}(c:a≠0):(nativeLinear a b).natDegree=1:=by
 apply Nat.le_antisymm
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk;ext j;rw[u2L,coeff_zero];split_ifs with h h'
  .omega
  .omega
  .rfl
 .apply le_natDegree_of_ne_zero
  intro z;have t:=u2L a b 1 0;rw[z,coeff_zero] at t;exact c (by simpa using t.symm)
lemma uA3L (w:ℕ)(d:1<= w) {a:R}(b:a≠0):
  wdeg w (nativeLinear a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 .apply (ug4 _ _ _).mpr
  intro k j i nz;rw[u2L] at nz;split_ifs at nz with h h'
  .rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero nz;omega
  .rcases h' with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a);have h0:a.natDegree≠0:=fun hz=> nz (by rw[derivative_of_natDegree_zero hz,coeff_zero])
   omega
  .simp at nz
 .have c:(((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw[u2L];simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr b
  have h:=(ug4 w _ _).mp le_rfl 1 0 a.natDegree c;omega
lemma uA3K (q:ℕ) {a:R}(c:a≠0):
  mixed q (nativeLinear a a.derivative)=q+seedDegree a:=by
 apply Nat.le_antisymm
 .apply (ujW _ _ _).mpr
  intro k j i nz;rw[u2L] at nz ⊢;split_ifs at nz ⊢ with h h'
  .rcases h with ⟨rfl,rfl⟩
   have v:=(uur a _).mp le_rfl i;omega
  .rcases h' with ⟨rfl,rfl⟩
   have v:=(uur _ _).mp (uDKj a) i;omega
  .simp at nz
 .have h:seedDegree a<= mixed q (nativeLinear a a.derivative)-q:=by
   apply (uur _ _).mpr;intro i
   by_cases z:a.coeff i=0
   .simp[z]
   .have v:=(ujW q _ _).mp le_rfl 1 0 i
     (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [u2L] using z)
    simpa [u2L] using (Nat.le_sub_of_add_le (by simpa [u2L] using v))
  have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr c
  have b:=(ujW q _ _).mp le_rfl 1 0 a.natDegree
   (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [u2L] using z)
  simp only[Nat.zero_add,Nat.mul_one] at b;omega
private lemma uAsL (p:R):
  contactDeriv (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j
 rcases k with _|(_|k)<;>rcases j with _|j <;>
  simp[uhv,coeff_dXBi,coeff_C,Finsupp.single_apply]
lemma uA3I (a:R):contactDeriv (nativeLinear a a.derivative)=0:=by
 have b:nativeLinear a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp[nativeLinear,cR,cY,C_mul]
 rw[b,u37,urS,urS,uAsL,uAsL,
  uBFe,uAci,uAsF]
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
noncomputable def evAt (x:K)(y:K[X])(z:K)(P:K[X]):
  LocalPoly (Polynomial K) →+* K[X]:=
 (evalLocal x (y.eval z) P).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z))))
lemma uATJ {w W s:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])(a:KerDIdx w W s->K[X]):
  evAt x y z P (localized x y a)=
   evalContact (ubu (∑ e,cC (a e)*ucS e.1) z) P:=by
 have b: ∀ f g:ContactPoly (Polynomial K),ubu (f*g) z=ubu f z*ubu g z:=by
  intro f g;unfold ubu;rw[Polynomial.map_mul]
 rw[show ubu (∑ e:KerDIdx w W s,cC (a e)*ucS e.1) z =
    ∑ e:KerDIdx w W s,ubu (cC (a e)*ucS e.1) z by
    unfold ubu;rw[Polynomial.map_sum],u4J]
 unfold localized;rw[map_sum];apply Finset.sum_congr rfl;intro e _
 change evalLocal x (y.eval z) P (evalZLocal _ z)=_
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  b,utc,utd,upN,u4I]
lemma uATK {w WF W s d:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])(a:KerDIdx w WF d->K[X])(c:KerDIdx w W s->K[X])(h b:ℕ)(L:Fibre K)(l:(localized x y a).coeff 0=(Polynomial.X:Fibre K)^h*L)(rows:remainderConditions (localized x y a) ((Polynomial.X:Fibre K)^h) L b (localized x y c))(k:evalContact (ubu (∑ e,cC (a e)*ucS e.1) z) P=0)(j:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b)∣evalContact (ubu (∑ e,cC (c e)*ucS e.1) z) P:=by
 let ev:=evAt x y z P
 have n:ev locW=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change evalLocal x (y.eval z) P (evalZLocal locW z)=_
  rw[uAuO,uAd2]
 have he:ev (Polynomial.X:(Fibre K)[X])=(Polynomial.X-C x)^2:=by
  change evalLocal x (y.eval z) P (evalZLocal locT z)=_
  rw[uAuN,uAd1]
 have g:IsCoprime ((Polynomial.X:K[X])-C x) (ev locW):=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro m
  have f:=dvd_iff_isRoot.mp m
  change (ev locW).eval x=0 at f
  rw[n] at f
  exact j (by simpa [sub_eq_zero] using f)
 have i:ev (C ((Polynomial.X:Fibre K)^h))=(ev locW)^h:=by
  calc
   _=ev ((C (Polynomial.X:Fibre K))^h):=congrArg ev (map_pow _ _ _)
   _=_:=map_pow ev _ _
 rw[<-uATJ x y z P c]
 exact miss_dvd ev _ _ _ ((Polynomial.X:Fibre K)^h) L l b rows
  ((uATJ x y z P a).trans k) he (i ▸ g.pow_right)
end ProximityPrize.SubmissionBinaryLower.u9N
namespace ProximityPrize.SubmissionBinaryLower.urK
open Polynomial ubi ubw ucq ucz
open u9N ul7 BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
lemma uzR (w W:ℕ)(G:ContactPoly (Polynomial K))(a:wdeg w G<= W)(z:K):
  wdeg w (ubu G z)<= W:=by
 rw[ug4] at a ⊢;intro k j i hn;apply a k j i;intro h;apply hn;simp[ubu,coeff_map,h]
lemma fitted {w W WF s d:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])(a:KerDIdx w WF d->K[X])(b:KerDIdx w W s->K[X])(V:LocalPoly (Polynomial K))(m:ℕ)(g:twOrdGE (localized x y b-localized x y a*V) m)(f:evalContact (ubu (∑ e,cC (a e)*ucS e.1) z) P=0)(c:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m)∣evalContact (ubu (∑ e,cC (b e)*ucS e.1) z) P:=by
 have h:=uAHO x (y.eval z) P c (u9B g z);change (Polynomial.X-C x)^(2*m)∣evAt x y z P (localized x y b-localized x y a*V) at h;rwa [map_sub,map_mul,uATJ,uATJ,f,zero_mul,sub_zero] at h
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
lemma uAYC (x:I↪K)(Q:K[X])(n:I->ℕ)(a: ∀ i,(X-C (x i))^(n i)∣Q)(c:Q.natDegree<∑ i,n i):Q=0:=by
 have b:(∏ i:I,(X-C (x i))^(n i))∣Q:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ ne
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e=> ne (x.injective e))))
  .exact fun i _=> a i
 by_contra q
 have d:=natDegree_le_of_dvd b q;rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at d;omega
end ueP
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_GroupOfGradedShearLine6407
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
section
open Polynomial ubi ubw uby
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
noncomputable def piece (d:ℕ)(P:PP R):PP R:=
 homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))
lemma uto (d k j:ℕ)(P:PP R):
  ((piece d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0:=by
 unfold piece;rw[uAhJ];split_ifs with h
 .simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw[Finset.sum_eq_single k]
  .simp[show d-k=j by omega]
  .intro i _ ne
   simp[ne]
  .intro a
   exact False.elim (a (Finset.mem_range.mpr (by omega)))
 .rfl
lemma u2e (d:ℕ)(P:PP R):Homogeneous d (piece d P):=
 uAUO _ _
lemma uAV9 {P:PP R} {d:ℕ}(h:Homogeneous d P):
  piece d P=P:=by
 ext k j;rw[uto];split_ifs with e
 .rfl
 .exact (h k j e).symm
lemma piece_sum (P:PP R)(T:ℕ)(bound: ∀ k j,k+j> T->(P.coeff k).coeff j=0):
  (∑ d∈Finset.range (T+1),piece d P)=P:=by
 ext k j;simp only[finsetSum_coeff,uto]
 by_cases h:k+j<= T
 .rw[Finset.sum_eq_single (k+j)]
  .simp
  .intro i _ ne
   simp[Ne.symm ne]
  .intro a
   exact False.elim (a (Finset.mem_range.mpr (by omega)))
 .rw[bound k j (by omega)]
  apply Finset.sum_eq_zero;intro d hd;have le:d<= T:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd);simp[show k+j≠d by omega]
end Ring
section Contact
variable {K:Type*} [CommRing K]
lemma uCn5 (P:ContactPoly K)(d:ℕ):
  contactDeriv (piece d P)=piece d (contactDeriv P):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;rw[uto]
 cases k with
 | zero=>
  simp only[uhv,ite_true,add_zero,coeff_dXBi,uto,zero_add];split_ifs<;>simp[*]
 | succ k=>
  simp only[uhv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
   coeff_add,coeff_dXBi,coeff_derivative,uto]
  have e:k+(j+1)=d↔k+1+j=d:=by omega
  by_cases h:k+1+j=d
  .have he:=e.mpr h
   rw[if_pos h,if_pos h,if_pos he]
  .have he: ¬ k+(j+1)=d:=fun hh=> h (e.mp hh)
   rw[if_neg h,if_neg h,if_neg he,derivative_zero,zero_mul,add_zero]
lemma uCn8 (w:ℕ)(P:ContactPoly K)(d:ℕ):
  wdeg w (piece d P)<= wdeg w P:=by
 apply (ug4 _ _ _).mpr;intro k j i ne;apply (ug4 _ _ _).mp le_rfl k j i;rw[uto] at ne;split_ifs at ne
 .exact ne
 .exact (ne (coeff_zero i)).elim
lemma uCn7 (P:ContactPoly K)(d:ℕ):
  (piece d P).natDegree<= P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr;intro k hk;ext j;rw[uto,coeff_eq_zero_of_natDegree_lt hk,coeff_zero];simp
end Contact
end
section
open Polynomial ubi ubw
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
local notation "PP" R => Polynomial (Polynomial R)
local notation (priority := high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
lemma uAV8 {P:PP R} {d:ℕ}(h:Homogeneous d P)(e:ℕ):
  piece e P=if e=d then P else 0:=by
 by_cases b:e=d
 .subst e
  rw[if_pos rfl,uAV9 h]
 .rw[if_neg b]
  ext k j;rw[uto];split_ifs with a
  .rw[h k j (by omega)]
   simp
  .simp
lemma uAjp {ι:Type*}(S:Finset ι)(f:ι-> PP R)(d:ℕ):
  piece d (∑ i∈S,f i)=∑ i∈S,piece d (f i):=by
 ext k j
 by_cases h:k+j=d<;>simp[uto,finsetSum_coeff,h]
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
end
section
open scoped Classical BigOperators
section
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
def grade (e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+(2*e.2.2.1+e.2.1)
end
section
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
def cut (J d:ℕ):ℕ:=d-J
def tax (w t J d:ℕ):ℕ:=cut J d*(w-1+t)
abbrev Diagonal (w W s J t d:ℕ):=
 KerDIdx w (W-tax w t J d) (s-cut J d)
end
end
end
section
open Polynomial ubi ubw uby
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
def legal (w W s J t d:ℕ)(e:Diagonal w W s J t d):Prop:=
 grade e.val=d-cut J d/\tax w t J d<= W/\cut J d<= s
abbrev ShearSlots (w W s J t:ℕ):=
 Σ d:Fin (W+1),{e:Diagonal w W s J t d.val // legal w W s J t d.val e}
noncomputable instance (w W s J t:ℕ):Fintype (ShearSlots w W s J t):=inferInstance
end
end ProximityPrize.SubmissionBinaryLower.ucF
end
section
namespace ProximityPrize.SubmissionBinaryLower.urJ
open Polynomial ubi ubw
open uck ucz udC
open ueF ug8
set_option maxHeartbeats 1800000
variable {K Reg Bad V:Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
variable {w W s q T:ℕ}
abbrev Targets (d c:Type*)(s m b J T H:ℕ):=
 (d × ubo.Tests m s b J (T+s*H)) ⊕
  (Σ _i:c,Σ a:Fin b,↥(testBox s J T H a.val))
variable (F:ContactPoly (Polynomial K))(rx:Reg->K)(ry:Reg->K[X])
variable (bx:Bad->K)(byv:Bad->K[X])(bf:Bad->(Fibre K)[X])(a L:Bad->Fibre K)
variable (m b J H:ℕ)(d:Bad->ℕ)
end ProximityPrize.SubmissionBinaryLower.urJ
namespace ProximityPrize.SubmissionBinaryLower.uBQp
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uACr udC ueF
open ug8 ukL umH urJ
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K I R B:Type*} [Field K] [CharP K 2] [Fintype I] [Fintype R] [Fintype B]
variable {w W WF s q T H:ℕ}
end ProximityPrize.SubmissionBinaryLower.uBQp
namespace ProximityPrize.SubmissionBinaryLower.ueS
open ubi ubw ukq
open scoped BigOperators
set_option maxHeartbeats 1600000
def tri (n:ℕ):=(Finset.range n).biUnion fun a=> (Finset.range (n-a)).image fun b=> (a,b)
private lemma even_sum (n:ℕ):(∑ i∈Finset.range n,2*i)=n*(n-1):=by rw[<-Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
private lemma cubic (n:ℕ):
  3*(∑ a∈Finset.range n,∑ b∈Finset.range (n-a),2*b)+n=n^3:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ'];simp only[Nat.add_sub_add_right,Nat.sub_zero,even_sum (n+1),Nat.add_sub_cancel];nlinarith only[ih]
lemma tri_sum (n j:ℕ):
  (∑ p∈tri n,(j+2*p.2))=j*(n*(n+1)/2)+(n^3-n)/3:=by
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,show (tri n).card=n*(n+1)/2 from card_tri n,mul_comm _ j];congr 1;unfold tri;rw[Finset.sum_biUnion]
 .trans ∑ a∈Finset.range n,∑ b∈Finset.range (n-a),2*b
  .apply Finset.sum_congr rfl;intro a _
   rw[Finset.sum_image (by intro x _ y _ h;exact (Prod.mk.inj h).2)]
  .have c:=cubic n;omega
 .intro a _ b _ h
  dsimp only[Function.onFun];rw[Finset.disjoint_left];rintro u huv hv;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp huv;obtain ⟨r,_,e⟩:=Finset.mem_image.mp hv;exact h (Prod.mk.inj e).1.symm
def basic (q n:ℕ):=q*(n*(n+1)/2)+(n^3-n)/3
def high (q n k:ℕ):=n*(k*(q+2)+k*(k-1)/2)+k*(n*(n-1))
lemma high_sum (q n a:ℕ):
  (∑ j∈Finset.Ico 2 a,∑ b∈Finset.range n,(q+j+2*b))=high q n (a-2):=by
 rw[Finset.sum_Ico_eq_sum_range];simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,even_sum];simp[high,Finset.sum_const,smul_eq_mul,<-Finset.mul_sum,Finset.sum_range_id]
 <;> ring_nf
 rw[<- Finset.mul_sum,Finset.sum_range_id]
def localMoment (m s:ℕ):=
 ∑ q∈Finset.range (min (s+1) m),
  let n:=m-q
  basic q n+(if q+1<= s then basic (q+1) n else 0) +
   (if q+2<= s then high q n (s-q+1-2) else 0)
lemma uAUn (m s:ℕ):(∑ i:LocalBasisIdx m s,localWeight i.1)=localMoment m s:=by
 rw[Finset.sum_coe_sort];unfold uvv localMoment;rw[Finset.sum_biUnion]
 .apply Finset.sum_congr rfl
  intro q hq;have z:q < min (s+1) m:=Finset.mem_range.mp hq;let c:=m-q;let k:=(Finset.range c).biUnion fun a=> (Finset.range (c-a)).image fun b=> (a,b)
  let d:=k.image fun ab=> (q,0,ab.1,ab.2)
  let f:=if q+1<=s then k.image fun ab=> (q,1,ab.1,ab.2) else ∅
  let g:=if q+2<=s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=> (Finset.range c).image fun b=> (q,j,0,b)
   else ∅
  have o:Disjoint d f:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[d,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[f] at hx1;split_ifs at hx1 with h
   .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   .simp at hx1
  have n:Disjoint (d ∪ f) g:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[g] at hx2;split_ifs at hx2 with h
   .simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩;rcases Finset.mem_union.mp hx01 with hx0 | hx1
    .simp only[d,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    .dsimp[f] at hx1;split_ifs at hx1 with h1
     .simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     .simp at hx1
   .simp at hx2
  change (∑ x∈d ∪ f ∪ g,localWeight x)=_;rw[Finset.sum_union n,Finset.sum_union o]
  have l (j:ℕ):(∑ e∈k.image (fun ab=> (q,j,ab.1,ab.2)),localWeight e)=basic (q+j) c:=by
   rw[Finset.sum_image]
   .exact tri_sum c (q+j)
   .intro a _ b _ e
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2
  have p:(∑ e∈d,localWeight e)=basic q c:=by simpa [d] using l 0
  have r:(∑ e∈f,localWeight e)=if q+1<= s then basic (q+1) c else 0:=by
   dsimp[f];split_ifs<;>simp[l]
  have t:(∑ e∈g,localWeight e)=if q+2<= s then high q c (s-q+1-2) else 0:=by
   dsimp[g];split_ifs with hk
   .rw[Finset.sum_biUnion]
    .trans ∑ j∈Finset.Ico 2 (s-q+1),∑ b∈Finset.range c,(q+j+2*b)
     .apply Finset.sum_congr rfl;intro j _
      rw[Finset.sum_image (by intro a _ b _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      rfl
     .exact high_sum _ _ _
    .intro j1 _ j2 _ hne
     dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact hne (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   .simp
  rw[p,r,t]
 .intro y _ q2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  have v:x.1=y:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have w:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   .rcases Finset.mem_union.mp h01 with h0 | h1
    .simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    .split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   .split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact hne (v.symm.trans w)
end ProximityPrize.SubmissionBinaryLower.ueS
section
namespace ProximityPrize.SubmissionBinaryLower.uf4
open ubi ubw uck ucz uf8
open udC urJ ubo uoH
open scoped BigOperators
set_option maxHeartbeats 1500000
def regularCost (J s m b:ℕ):=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.uf4
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubt
open ubi ubw uf8 ucz unw
open urJ ueS uf4
open scoped BigOperators
set_option maxHeartbeats 1800000
def gMoment (w W s:ℕ):=uACk w W s+globalSlope w W s
noncomputable section
def fmSumTo (f:ℕ->ℕ)(n:ℕ):ℕ:=
 Nat.rec 0 (fun k acc=> Nat.add acc (f k)) n
lemma fmSum_eq (f:ℕ->ℕ)(n:ℕ): ∑ k∈Finset.range n,f k=fmSumTo f n:=by
 induction n with
 | zero=> rfl
 | succ n ih=> rw[Finset.sum_range_succ,ih];rfl
lemma u4Q (a b x y:ℕ):
  (if a<=b then x else y)=cond (Nat.ble a b) x y:=by
 by_cases h:a<=b
 .simp only[h,ite_true,Nat.ble_eq_true_of_le h];rfl
 .simp only[h,ite_false]
  have:Nat.ble a b=false:=by
   cases e:Nat.ble a b
   .rfl
   .exact absurd (Nat.le_of_ble_eq_true e) h
  rw[this];rfl
def fmE1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmE1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmE1 wY W k 1) 0)) (Nat.add s 1)
lemma fmE_eq (wY W s:ℕ):udw wY W s=fmE wY W s:=by
 unfold udw fmE;rw[fmSum_eq];congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add];simp only[u4Q,fmE1]
 rfl
lemma uCEW (a b c d x:ℕ):
  (if a<=b/\c<=d then x else 0)=cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0:=by
 rw[<- u4Q,<- u4Q]
 by_cases h1:a<=b<;>by_cases h2:c<=d<;>simp[h1,h2]
lemma fm_min (a b:ℕ):min a b=cond (Nat.ble a b) a b:=by rw[<- u4Q];by_cases h:a<=b<;>simp[h]<;>omega
def fmYB (wY a r:ℕ):ℕ:=
 Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div a (Nat.mul 2 wY)) 1) (Nat.add (Nat.div a 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div a (Nat.mul 2 wY))) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1)) 2)))
  (Nat.sub (Nat.mul (Nat.mul (Nat.div a (Nat.mul 2 wY)) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div a 2) 1))
   (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div a (Nat.mul 2 wY))) (Nat.add (Nat.div a (Nat.mul 2 wY)) 1))
    (Nat.add (Nat.mul 2 (Nat.div a (Nat.mul 2 wY))) 1)) 3))
def fmY1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (fmYB wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0
def fmY (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmY1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmY1 wY W k 1) 0)) (Nat.add s 1)
lemma fmY_eq (wY W s:ℕ):uACk wY W s=fmY wY W s:=by
 unfold uACk fmY;rw[fmSum_eq];congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add];simp only[u4Q,fmY1,fmYB,uAnZ]
 rfl
def fmS1 (w W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
  (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0
def fmS (w W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmS1 w W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmS1 w W k 1) 0)) (Nat.add s 1)
lemma fmS_eq (w W s:ℕ):globalSlope w W s=fmS w W s:=by
 unfold unw.globalSlope fmS;rw[fmSum_eq];congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add];simp only[uCEW,u4Q,fmS1]
 rfl
def fmG (w W s:ℕ):ℕ:=Nat.add (fmY w W s) (fmS w W s)
lemma fmG_eq (w W s:ℕ):gMoment w W s=fmG w W s:=by
 unfold gMoment fmG;rw[fmY_eq,fmS_eq];rfl
def fmR (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
lemma fmR_eq (m s:ℕ):rankKerD m s=fmR m s:=by
 unfold rankKerD fmR;rw[fm_min,fmSum_eq];simp only[u4Q]
 rfl
def fmBasic (q n:ℕ):ℕ:=
 Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def fmHigh (q n k:ℕ):ℕ:=
 Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
  (Nat.mul k (Nat.mul n (Nat.sub n 1)))
def fmL (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (fmBasic q (Nat.sub m q))
   (cond (Nat.ble (Nat.add q 1) s) (fmBasic (Nat.add q 1) (Nat.sub m q)) 0))
   (cond (Nat.ble (Nat.add q 2) s) (fmHigh q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
lemma fmL_eq (m s:ℕ):localMoment m s=fmL m s:=by
 unfold localMoment fmL;rw[fm_min,fmSum_eq];simp only[u4Q,basic,high,fmBasic,fmHigh,pow_succ,pow_zero,one_mul]
 rfl
lemma ubs (m s A B:ℕ)(a:fmR m s=A)(b:fmL m s=B):
  rankKerD m s=A/\localMoment m s=B:=by
 rw[fmR_eq,fmL_eq];exact ⟨a,b⟩
end
def sourceSize (w W s q T:ℕ):ℤ:=
 (udw w W s:ℤ)*(T+1)-(q:ℤ)*gMoment w W s
def localSize (m s q T:ℕ):ℤ:=
 (rankKerD m s:ℤ)*(T+1)-(q:ℤ)*localMoment m s
lemma u25 (w W s q T:ℕ)(a:1< w)(cap:q*(W/(w-1))<= T+1):
  (Fintype.card (Slots w W s q T):ℤ)=sourceSize w W s q T:=by
 have h:=global_dim w W s q T a cap;rw[uAg0 _ _ _ (by omega)] at h
 have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold sourceSize gMoment
 push_cast
 linarith only[he]
lemma u7k (m s q T:ℕ)(cap:q*(s+2*m)<= T+1):
  (Fintype.card (Seeds m s q T):ℤ)=localSize m s q T:=by
 have h:=local_dim m s q T cap;rw[uAUn] at h;have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold localSize;linarith only[he]
end ProximityPrize.SubmissionBinaryLower.ubt
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYM
open ubi ubw ukq unw
open ueS ubt
open scoped BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.uAYM
end
section
namespace ProximityPrize.SubmissionBinaryLower.u9O
open uAYM
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*} [Fintype I]
noncomputable def count (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> min (k i) 3=j).card
def primaryOrder (m b k:ℕ):=if k=2 then m else m-b
end ProximityPrize.SubmissionBinaryLower.u9O
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucK uck uf8 ucz
open ucF
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
section Map
variable {A B:Type*} [CommRing A] [CommRing B]
noncomputable def mapCPoly (f:A→+*B):ContactPoly A→+*ContactPoly B:=
 mapRingHom (mapRingHom (mapRingHom f))
lemma uA8k (f:A→+*B)(P:ContactPoly A):
  mapCPoly f (contactDeriv P)=contactDeriv (mapCPoly f P):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 simp only[mapCPoly,coe_mapRingHom,coeff_map,uhv,coeff_add,coeff_dXBi,coeff_derivative,
  map_add,map_mul,map_natCast,map_one]
 cases k with
 | zero=> simp
 | succ k=>
  simp[coeff_derivative];rw[<-coeff_map,Polynomial.map_mul];congr 2;simp
end Map
section Seed
variable {K:Type} [Field K] [CharP K 2]
end Seed
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
variable {K:Type} [Field K] [CharP K 2]
variable {w W s:ℕ}
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueP
open Polynomial ubi ubw
open ucz ujb ucF uby
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L:Type} [Field L] [CharP L 2] {E:Type*} [Fintype E]
end ProximityPrize.SubmissionBinaryLower.ueP
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucP
open Polynomial ubi ubw ucz ujb
open ueP
open scoped BigOperators Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
end ProximityPrize.SubmissionBinaryLower.ucP
end
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ubw ucn
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Finite
variable {K:Type*} [Field K] [CharP K 2]
def OrdinaryOrder (P:BiPoly K)(m:ℕ):Prop:=
 ∀ i j,i+j< m->(P.coeff j).coeff i=0
noncomputable def blow:BiPoly K→+*BiPoly K:=
 compRingHom (C (X:K[X])*X)
lemma blow_coeff (P:BiPoly K)(j:ℕ):((blow P).coeff j)=(X:K[X])^j*P.coeff j:=by
 change (P.comp (C (X:K[X])*X)).coeff j=_;rw[comp_C_mul_X_coeff,mul_comm]
lemma upL (P:BiPoly K)(m:ℕ)(b:OrdinaryOrder P m):
  C (X:K[X])^m∣blow P:=by
 rw[<-map_pow,C_dvd_iff_dvd_coeff];intro j;rw[blow_coeff]
 by_cases a:m<= j
 .exact dvd_mul_of_dvd_left (pow_dvd_pow _ a) _
 .have c:X^(m-j)∣P.coeff j:=X_pow_dvd_iff.mpr
   (fun i hi=> b i j (by omega))
  rw[show m=j+(m-j) by omega,pow_add]
  exact mul_dvd_mul dvd_rfl c
noncomputable def corrected (f h:BiPoly K):BiPoly K:=
 C (X:K[X])*f+X*h
lemma uBhx (f h:BiPoly K)(a:K)(i:a≠0)(b:h.map (evalRingHom 0)=monomial 4 a)(e:OrdinaryOrder (corrected f h) 5):
  OrdinaryOrder (corrected f h) 5/\¬OrdinaryOrder (corrected f h) 6:=by
 refine ⟨e,?_⟩;intro g
 have d:(corrected f h).map (evalRingHom 0)=monomial 5 a:=by
  unfold corrected;rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,b];simp only[coe_evalRingHom,eval_X,C_0,zero_mul,zero_add];rw[mul_comm,monomial_mul_X]
 have c:=congrArg (fun p:K[X]=> p.coeff 5) d
 simp only[coeff_map,coe_evalRingHom,coeff_monomial_same] at c;rw[<-coeff_zero_eq_eval_zero,g 0 5 (by decide)] at c
 exact i c.symm
private lemma uDh5 (P:K[X])(x:K):
  X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative:=by
 rw[X_pow_dvd_iff];intro j below;rcases (show j=0\/j=1 by omega) with rfl|rfl
 .simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero]
 .rw[coeff_add,coeff_sub]
  have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
   rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
   simp
  rw[e];simp[CharTwo.add_self_eq_zero]
lemma unu (P:K[X])(p:BiPoly K)(x y:K):
  (shiftBi x y p).eval (taylor x P-C y)=taylor x (p.eval P):=by
 unfold shiftBi;rw[eval_comp,eval_add,eval_C,eval_X];have e:C y+(taylor x P-C y)=taylor x P:=by ring
 rw[e];simp only[taylor_apply];have a:=Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P;simpa only [coe_compRingHom,add_comm] using a
lemma uBcn {f h:BiPoly K}(P:K[X])(x y:K)(c:P.eval x=y)(l:f.eval P=h.eval P*P.derivative)(n:OrdinaryOrder (shiftBi x y h) 3)(o:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5):
  ∃ Q V W:BiPoly K,
   blow (shiftBi x y h)=C (X:K[X])^3*V /\
   blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W /\
   ∃ U:K[X],Q=C U/\X*U=taylor x P-C y /\
    (∀ j,(X^j∣V.eval U/\X^j∣W.eval U)↔X^(j+3)∣taylor x (h.eval P)):=by
 have i:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,c]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using i)
 obtain ⟨V,v⟩:=upL _ 3 n
 obtain ⟨W,k⟩:=upL _ 5 o
 have a:=congrArg (fun p:BiPoly K=> p.eval U) v
 have b:=congrArg (fun p:BiPoly K=> p.eval U) k
 have e:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at a
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at b
 have g:X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U:=by
  unfold corrected at b
  simpa only [eval_add,eval_mul,eval_C,eval_X,unu] using b
 rw[l,taylor_mul,taylor_derivative] at g
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[<-c]
  exact uDh5 P x
 obtain ⟨D,d⟩:=rem
 have wv:W.eval U=V.eval U*D:=by
  have m:X^5*W.eval U=X^5*(V.eval U*D):=by
   rw[<-g]
   calc
    _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
    _=_:=by rw[a,d];ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) m
 refine ⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
 intro j
 constructor
 .rintro ⟨hV,_⟩
  rw[a,show j+3=3+j by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hV
 .intro z
  have h:X^j∣V.eval U:=by
   rw[a,show j+3=3+j by omega,pow_add] at z
   exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
  exact ⟨h,by rw[wv];exact dvd_mul_of_dvd_left h _⟩
end Finite
end ProximityPrize.SubmissionBinaryLower.ucD
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial ubi ubw ucK uck
open uf8 ucz ubt
open scoped BigOperators
set_option maxHeartbeats 1500000
lemma uA9A {K I:Type*} [Field K] [CharP K 2] [Fintype I](x:I ↪ K)(y:I->K[X])(hy: ∀ i,(y i).natDegree<=1)(w W m s A T:ℕ)(hw:1< w)(n:W<2*A*m)(g:1*(W/(w-1))<= T+1)(l:1*(s+2*m)<= T+1)(a:(Fintype.card I:ℤ)*localSize m s 1 T<sourceSize w W s 1 T):
  ∃ Q:ContactPoly (Polynomial K),Q≠0/\contactDeriv Q=0 /\
   Q.natDegree<= s/\wdeg w Q<= W/\wYZ 1 Q<= T /\
   ∀ (z:K)(P:K[X])(S:Finset I),P.natDegree<= w→A<= S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->evalContact (ubu Q z) P=0:=by
 classical
 let d (_:I):=m;let c (_:I):=0;let f:KerDIdx w 0 0->K[X]:=0;let b:=primary (W:=W) (s:=s) (q:=1) (T:=T) (H:=0) d c x y f;let rows:=I × Seeds m s 1 T
 let aa:Global K w W s 1 T →ₗ[K] (rows->K):=
  LinearMap.pi fun i=> (LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp
   (b.comp (LinearMap.inl K _ _)))
 have t:Fintype.card rows<Fintype.card (Slots w W s 1 T):=by
  change Fintype.card (I × Seeds m s 1 T)<_;rw[Fintype.card_prod];rw[<-u7k m s 1 T l,<-u25 w W s 1 T hw g] at a;exact_mod_cast a
 obtain ⟨u,hu,hrows⟩:=uAAg aa t;have p:b (u,0)=0:=by funext i r;exact congrFun hrows (i,r)
 have hf:mixed 1 (∑ e,cC (f e)*ucS e.1)<=0:=by
  rw[ujW];simp[f,cC]
 let G:=source 1 T u;obtain ⟨dg,gs,gw,gh⟩:=unI (by omega:0< w) u
 have ne:G≠0:=by
  intro hz;apply hu
  rw[<-u5N (by omega:0< w) u]
  change uf8.read w W s 1 T G=0;rw[hz];funext j;simp[uf8.read,coord]
 have ord (i:I):twOrdGE (localized (x i) (y i) (decode (width 1 T) u)) m:=by
  have h:=uyy d c x y f (by omega:0< w) (Nat.zero_le s) (Nat.zero_le T) hy hf (u,0) p i
  have v:localized (x i) (y i) f=0:=by simp[localized,f,locC]
  rw[v,zero_mul,sub_zero (G:=LocalPoly (Polynomial K))] at h;exact h
 have o:wYZ 1 G<= T:=by
  rw[wYZ_le_iff];intro k j i hn;have h:=(ujW _ _ G).mp gh k j i hn;omega
 refine ⟨G,ne,dg,gs,gw,o,?_⟩;intro z P S hP hS fit;exact uAuM x y (by omega) n (decode (width 1 T) u) ord z P hP S hS fit
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.ucF
open ubw
section
open scoped Classical
set_option maxHeartbeats 1500000
def flatCharge (w t J:ℕ)(e:ℕ×ℕ×ℕ×ℕ):ℕ:=
 e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*cut J (grade e)
abbrev FlatSlots (w W s J t:ℕ):=
 {e:KerDIdx w W s // 2*e.val.2.2.1+e.val.2.1<= J/\flatCharge w t J e.val<= W}
private lemma uAvG (w t J d k r i x:ℕ)(a:k+(2*i+r)=d-cut J d):
  flatCharge w t J (k+cut J d,r,i,x) =
   k*(w-1)+r*w+2*i*w+2*x+tax w t J d:=by
 have dt:k+cut J d+(2*i+r)=d:=by unfold cut at *;omega
 simp only[flatCharge,grade,dt,tax];ring
private lemma uDL9 {w W s J t:ℕ} {x y:ShearSlots w W s J t}(d:x.1.val=y.1.val)(e:x.2.val.val=y.2.val.val):x=y:=by
 obtain ⟨u,x⟩:=x;obtain ⟨v,y⟩:=y;have a:u=v:=Fin.ext d;subst v;exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))
noncomputable def uCD5 (w W s J t:ℕ)(hw:1< w):
  ShearSlots w W s J t ≃ FlatSlots w W s J t where
 toFun z:=by
  obtain ⟨d,e⟩:=z;obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩:=e;obtain ⟨gd,tw,ss⟩:=h;change k+(2*i+r)=d.val-cut J d.val at gd;have ord:2*i+r<= J:=by unfold cut at *;omega
  obtain ⟨rr,ks,kw⟩:=(uew _ _ _ (by omega) _ _ _ _).mp mem
  have affine:=uAvG w t J d.val k r i x gd;have weight:flatCharge w t J (k+cut J d.val,r,i,x)<= W:=by omega
  refine ⟨⟨(k+cut J d.val,r,i,x),?_⟩,ord,weight⟩;apply (uew _ _ _ (by omega) _ _ _ _).mpr
  refine ⟨rr,by omega,?_⟩
  simpa only [flatCharge] using (show (k+cut J d.val)*(w-1)+r*w+2*i*w+2*x<= W by
   have expanded:=weight;unfold flatCharge at expanded;dsimp only at expanded;omega)
 invFun z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z;change flatCharge w t J (k,r,i,x)<= W at weight;let d:=k+(2*i+r);let ell:=cut J d;change 2*i+r<= J at ord;have ek:ell<= k:=by unfold ell cut d;omega
  have dd:k-ell+(2*i+r)=d-cut J d:=by
   change _=d-ell;omega
  obtain ⟨rr,ks,kw⟩:=(uew _ _ _ (by omega) _ _ _ _).mp mem
  have dw:d<= W:=by
   have hk:=Nat.mul_le_mul_left k (show 1<= w-1 by omega)
   have hr:=Nat.mul_le_mul_left r (show 1<= w by omega)
   have hi:=Nat.mul_le_mul_left (2*i) (show 1<= w by omega)
   simp only[Nat.mul_one] at *;change k+(2*i+r)<= W;omega
  have affine:=uAvG w t J d (k-ell) r i x dd;have ex:k-ell+cut J d=k:=Nat.sub_add_cancel ek;rw[ex] at affine;have tw:tax w t J d<= W:=by omega
  have ss:cut J d<= s:=ek.trans (by omega)
  have mm:(k-ell,r,i,x)∈ulV w (W-tax w t J d) (s-cut J d):=by
   apply (uew _ _ _ (by omega) _ _ _ _).mpr
   refine ⟨rr,?_,?_⟩
   .change k-ell+r<= s-ell
    omega
   .omega
  exact ⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
 left_inv z:=by
  obtain ⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩:=z
  have e:k+cut J d+(2*i+r)=d:=by
   change k+(2*i+r)=d-cut J d at gd;unfold cut at *;omega
  apply uDL9
  .exact e
  .change (k+cut J d-cut J (k+cut J d+(2*i+r)),r,i,x)=(k,r,i,x)
   rw[e,Nat.add_sub_cancel]
 right_inv z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z;apply Subtype.ext;apply Subtype.ext;change (k-cut J (k+(2*i+r))+cut J (k+(2*i+r)),r,i,x)=(k,r,i,x)
  have ek:cut J (k+(2*i+r))<= k:=by
   change 2*i+r<= J at ord;unfold cut;omega
  rw[Nat.sub_add_cancel ek]
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def flatWidth (w W s J t k r i:ℕ):ℕ:=
 if k+r<= s/\2*i+r<= J/\flatCharge w t J (k,r,i,0)<= W then
  (W-flatCharge w t J (k,r,i,0))/2+1
 else 0
lemma uAvB (w W s J t k r i x:ℕ):
  x< flatWidth w W s J t k r i ↔
   k+r<= s/\2*i+r<= J/\flatCharge w t J (k,r,i,x)<= W:=by
 have e:flatCharge w t J (k,r,i,x)=flatCharge w t J (k,r,i,0)+2*x:=by
  simp[flatCharge,grade];omega
 rw[e];unfold flatWidth;split_ifs with h
 .obtain ⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and];omega
 .constructor
  .intro a
   omega
  .rintro ⟨hs,hj,hw⟩
   exact (h ⟨hs,hj,by omega⟩).elim
abbrev NestedSlots (w W s J t:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (flatWidth w W s J t k.val r.val i.val)
noncomputable def uCD6 (w W s J t:ℕ)(hw:1< w):
  FlatSlots w W s J t ≃ NestedSlots w W s J t where
 toFun e:=by
  obtain ⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩:=e;change 2*i+r<= J at hj;obtain ⟨rr,kr,_⟩:=(uew w W s (by omega) k r i x).mp p
  exact ⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
   ⟨x,(uAvB w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
 invFun e:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩:=e;have h:x< flatWidth w W s J t k r i:=hx;obtain ⟨kr,hj,hw'⟩:=(uAvB w W s J t k r i x).mp h
  have base:k*(w-1)+r*w+2*i*w+2*x<= W:=by
   unfold flatCharge at hw';dsimp only at hw';omega
  exact ⟨⟨(k,r,i,x),(uew w W s (by omega) k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
 left_inv:=by
  rintro ⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩;apply Subtype.ext;apply Subtype.ext
  rfl
 right_inv:=by
  rintro ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
  rfl
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.ucF
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
end
section
set_option maxHeartbeats 1800000
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.udH
section
open Polynomial ubi ubw
open ucF uACu
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
variable {A:Type*} [CommRing A]
def TotalCap (P:ContactPoly A)(d:ℕ):Prop:=
 ∀ k j,d< k+j->(P.coeff k).coeff j=0
lemma uDjJ {P:ContactPoly A} {d e:ℕ}(h:TotalCap P d)(a:d<= e):
  TotalCap P e:=fun k j gt=> h k j (a.trans_lt gt)
private lemma caps_exist (P:ContactPoly A): ∃ d,TotalCap P d:=by
 refine ⟨P.natDegree+ydeg P,?_⟩;intro k j large
 by_contra ne
 have b:k<= P.natDegree:=by
  apply le_natDegree_of_ne_zero;intro z;exact ne (by simp[z])
 have a:=(le_natDegree_of_ne_zero ne).trans ((uD11 _ _).mp le_rfl k);omega
noncomputable def totalDegree (P:ContactPoly A):ℕ:=Nat.find (caps_exist P)
lemma upw {P:ContactPoly A} {d:ℕ}:
  totalDegree P<= d↔TotalCap P d:=by
 constructor
 .intro h
  exact uDjJ (Nat.find_spec (caps_exist P)) h
 .exact Nat.find_min' (caps_exist P)
lemma uAzu (P:ContactPoly A)(g:P≠0):piece (totalDegree P) P≠0:=by
 intro z;let d:=totalDegree P;have a:TotalCap P d:=(upw).mp le_rfl
 by_cases h:d=0
 .have e:=piece_sum P d a
  rw[h,show (0:ℕ)+1=1 by decide,Finset.sum_range_one] at e
  have zz:piece d P=0:=z;rw[<-h,zz] at e;exact g e.symm
 .have c:TotalCap P (d-1):=by
   intro k j gt
   by_cases b:d< k+j
   .exact a _ _ b
   have f:k+j=d:=by omega
   have zz:piece d P=0:=z;have ec:=congrArg (fun Q:ContactPoly A=> (Q.coeff k).coeff j) zz
   rw[uto,if_pos f,coeff_zero,coeff_zero] at ec;exact ec
  have i:d<= d-1:=upw.mpr c;omega
lemma uCNw (P Q:ContactPoly A)(d e:ℕ)(f:TotalCap P d)(g:TotalCap Q e):
  piece (d+e) (P*Q)=piece d P*piece e Q:=by
 classical
 have b:=piece_sum P d f;have c:=piece_sum Q e g
 conv_lhs=> rw[<-b,<-c]
 rw[Finset.sum_mul]
 simp_rw[Finset.mul_sum,uAjp]
 rw[Finset.sum_eq_single d]
 .rw[Finset.sum_eq_single e]
  .exact uAV9 (u7S (u2e d P) (u2e e Q))
  .intro j hj jne
   have a:d+e≠d+j:=by omega
   rw[uAV8 (u7S (u2e d P) (u2e j Q)),if_neg a]
  .simp
 .intro i hi ine
  apply Finset.sum_eq_zero;intro j hj;have h:=Finset.mem_range.mp hi;have k:=Finset.mem_range.mp hj;have a:d+e≠i+j:=by omega
  rw[uAV8 (u7S (u2e i P) (u2e j Q)),if_neg a]
 .simp
lemma uDAK [IsDomain A](P Q:ContactPoly A)(p:P≠0)(q:Q≠0):
  totalDegree P+totalDegree Q<= totalDegree (P*Q):=by
 by_contra! large
 have a:piece (totalDegree P+totalDegree Q) (P*Q)=0:=by
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;rw[uto];split_ifs with h
  .rw[(upw.mp le_rfl) k j (large.trans_le (le_of_eq h.symm)),coeff_zero,coeff_zero]
  .rw[coeff_zero,coeff_zero]
 rw[uCNw P Q _ _ (upw.mp le_rfl) (upw.mp le_rfl)] at a;exact (mul_ne_zero (uAzu P p) (uAzu Q q)) a
lemma u5n {P:ContactPoly A} {d:ℕ}(h:TotalCap P d)(k:ℕ)(a:P.coeff k≠0):(P.coeff k).natDegree+k<= d:=by
 by_contra! gt
 have v:(P.coeff k).coeff (P.coeff k).natDegree≠0:=
  leadingCoeff_ne_zero.mpr a
 exact v (h _ _ (by omega))
lemma urD (P:ContactPoly A)(d:P.natDegree=1)(b:(P.coeff 0).natDegree<=5)(a:(P.coeff 1).natDegree=4):
  totalDegree P=5:=by
 apply Nat.le_antisymm
 .apply upw.mpr
  intro k j h;rcases k with _|(_|k)
  .exact coeff_eq_zero_of_natDegree_lt (b.trans_lt (by omega))
  .exact coeff_eq_zero_of_natDegree_lt (a.le.trans_lt (by omega))
  .rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k+2),coeff_zero]
 .by_contra! small
  have c:(P.coeff 1).coeff 4≠0:=by
   rw[<-a,coeff_natDegree];apply leadingCoeff_ne_zero.mpr;intro e;rw[e,natDegree_zero] at a;exact (by decide:(0:ℕ)≠4) a
  exact c ((upw.mp le_rfl) 1 4 (by omega))
end
section
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev TotalSlots (w W s q T d:ℕ):=
 {i:Slots w W s q T // grade i.1.val<= d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (TotalSlots w W s q T d-> K)→ₗ[K](Slots w W s q T-> K) where
 toFun u i:=if h:grade i.1.val<= d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i;let pos:=grade i.1.val<= d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0) =
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i;let pos:=grade i.1.val<= d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0) =
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (Slots w W s q T-> K)→ₗ[K](TotalSlots w W s q T d-> K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma uAHj (w W s q T d:ℕ)(u:TotalSlots w W s q T d-> K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩;change (if h:grade i.1.val<= d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩;rw[dif_pos hi]
private lemma uAEd {w W s q T d:ℕ}(u:TotalSlots w W s q T d-> K)(e:KerDIdx w W s)(h: ¬grade e.val<= d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e)=> extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i;change (if hi:grade e.val<= d then u ⟨⟨e,i⟩,hi⟩ else 0)=0;rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private lemma uBU3 {R:Type*} [CommRing R](e:ℕ×ℕ×ℕ×ℕ)(c:e.2.1<2):
  TotalCap (ucS (A:=R) e) (grade e):=by
 rcases e with ⟨k,r,b,a⟩;change r<2 at c;intro l j hj;apply Polynomial.ext;intro i;rw[uAas k r b a c,coeff_zero];change 2*b+r+k< l+j at hj
 by_cases d:r=0
 .rw[if_pos d]
  have e: ¬ (l=k/\j=2*b/\i=2*a):=by
   rintro ⟨lh,jh,_⟩;omega
  rw[if_neg e]
 .rw[if_neg d]
  have f:r=1:=by omega
  have e: ¬ ((l=k/\j=2*b+1/\i=2*a) \/
    (l=k+1/\j=2*b/\i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
lemma u5o {w W s q T d:ℕ}(a:0< w)(u:TotalSlots w W s q T d-> K):
  totalDegree (source q T (extend w W s q T d u))<= d:=by
 apply upw.mpr;intro k j large;unfold source;simp only[finsetSum_coeff];apply Finset.sum_eq_zero;intro e _
 by_cases h:grade e.val<= d
 .simp only[cC,coeff_C_mul]
  have r:=((uew _ _ _ a _ _ _ _).mp e.property).1;rw[uBU3 e.val r k j (h.trans_lt large),mul_zero]
 .rw[uAEd u e h]
  simp[cC]
lemma span_total [CharP K 2] {w W s q T d:ℕ}(a:0< w)(P:ContactPoly (Polynomial K))(f:contactDeriv P=0)(sp:P.natDegree<= s)(g:wdeg w P<= W)(c:mixed q P<= T)(h:totalDegree P<= d):
  ∃ u:TotalSlots w W s q T d-> K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=uAXN a P f sp g c;let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i;change (if hi:grade i.1.val<= d then v i else 0)=v i;split_ifs with hi
  .rfl
  .have b:=u5N a v
   rw[hv] at b;rw[<-congrFun b i];unfold uf8.read coord
   have top:d < i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1):=by
    unfold grade at hi;omega
   have e:=(upw.mp h) i.1.val.1 _ top;rw[e];simp
 exact ⟨u,by rw[e];exact hv⟩
noncomputable def totalMultiples (F:ContactPoly (Polynomial K))(w W s q T d:ℕ):
  (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)-> K)→ₗ[K]
   (TotalSlots w W s q T d-> K):=
 (restrict w W s q T d).comp ((multiples F w W s q T).comp
  (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)))
lemma uAWX [CharP K 2](F:ContactPoly (Polynomial K))(w W s q T d:ℕ)(b:0< w)(j:Irreducible F)(k:0< F.natDegree)(n:contactDeriv F=0)(m:Irreducible (liftCRat F))(u:TotalSlots w W s q T d-> K)(g:u∉LinearMap.range (totalMultiples F w W s q T d)):
  resultant F (source q T (extend w W s q T d u)) F.natDegree s≠0:=by
 let v:=extend w W s q T d u;let G:=source q T v;obtain ⟨gD,gs,gW,gT⟩:=unI b v;have l:uf8.read w W s q T G=v:=u5N b v
 have f:G≠0:=by
  intro h;have r:v=0:=by rw[<-l,h];funext i;simp[uf8.read,coord]
  have uz:u=0:=by
   rw[<-uAHj w W s q T d u];change restrict w W s q T d v=0;rw[r,map_zero]
  exact g (uz ▸ Submodule.zero_mem _)
 apply uABr F G F.natDegree s m rfl k gs f;rintro ⟨c,h⟩;obtain ⟨P,e,pD,ps,pW,pT⟩:=uAaA j k f n gD q T w W s gs gW gT ⟨c,h⟩;have p:P≠0:=right_ne_zero_of_mul (e ▸ f)
 have yd:totalDegree P<= d-totalDegree F:=by
  have o:totalDegree G<= d:=u5o b u;rw[e] at o;have t:=uDAK F P j.ne_zero p;omega
 obtain ⟨a,ea⟩:=span_total b P pD ps pW pT yd;apply g;refine ⟨a,?_⟩
 change restrict w W s q T d
  (uf8.read w W s q T (F*source q (T-mixed q F) (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F) a)))=u
 rw[ea,<-e,l];exact uAHj w W s q T d u
