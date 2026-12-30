import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
lemma uCcw (M J E source:F[X])(i:ℕ)(h: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)(j:J=M*E+source)(b:ℕ)(e:E.natDegree≤b)(s:source.natDegree≤b):
  (hasseD i J E).natDegree≤E.natDegree+b:=by
 let ℓ:=2^(0:ℕ)
 have a:=uAAy M J E source 0 i (by simpa using j)
 change (hasseD i J E)^ℓ=_ at a
 have p:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have d:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have f:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have c:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have t:1≤k:=(Finset.mem_Icc.mp hk).1
  have l:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have o:=u2G M h (k*ℓ) l
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right o _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have g:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left c _
   _=2*(ℓ*E.natDegree):=by ring
 have m:((hasseD i J E)^ℓ).natDegree≤E.natDegree+b:=by
  rw[a]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le d f)
  have q:ℓ*E.natDegree≤b:=by simpa [ℓ] using e
  exact max_le (ha.trans (by omega)) (g.trans (by omega))
 simpa [ℓ] using m
lemma u2a (P U:F[X])(k i:ℕ)(c:i≤2^k):
  hasseDeriv i (P^(2^k)*U) =
   P^(2^k)*hasseDeriv i U +
    if i=2^k then P.derivative^(2^k)*U else 0:=by
 have d:0<2^k:=by positivity
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rw[Finset.sum_range_succ']
 simp only[hasseDeriv_zero,LinearMap.id_apply,Nat.sub_zero]
 rw[add_comm]
 congr 1
 split_ifs with h
 ·rw[Finset.sum_eq_single_of_mem (i-1) (Finset.mem_range.mpr (by omega))]
  ·have h1:i-1+1=1*2^k:=by omega
   rw[h1,uyv,hasseDeriv_one,one_mul,h,Nat.sub_self,
    hasseDeriv_zero,LinearMap.id_apply]
  ·intro a ha han
   have b:=Finset.mem_range.mp ha
   rw[unl k (a+1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
 ·apply Finset.sum_eq_zero
  intro a ha
  have b:=Finset.mem_range.mp ha
  rw[unl k (a+1)
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),zero_mul]
lemma u7w (x:F)(J E:F[X])(g:J≠0)(o:E.eval x≠0)(k:ℕ)(b:2^k∣J.rootMultiplicity x)(c:hasseD (2^k) J E=0):
  2^(k+1)∣J.rootMultiplicity x:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have m:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff g x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr (show IsRoot U x from h))
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,b⟩:=b
 by_contra hb
 have ho:d % 2=1:=by
  by_contra hc
  apply hb
  refine ⟨d/2,?_⟩
  rw[b,pow_succ,mul_assoc]
  exact congrArg (fun a:ℕ=> 2^k*a) (show d=2*(d/2) by omega)
 let T:=X-C x
 let A:=T^(d/2)
 have e:J=A^(2^(k+1))*(T^(2^k)*U):=by
  change J=(T^(d/2))^(2^(k+1))*(T^(2^k)*U)
  rw[← mul_assoc,← pow_mul,← pow_add]
  have n:d/2*2^(k+1)+2^k=J.rootMultiplicity x:=by
   rw[b,pow_succ]
   calc
    _=2^k*(2*(d/2)+1):=by ring
    _=_:=congrArg (fun a:ℕ=> 2^k*a) (by omega)
  rw[n]
  exact hU
 have l:A^(2^(k+1))≠0:=by
  intro hc
  rw[e,hc,zero_mul] at g
  contradiction
 have f:2^k<2^(k+1):=by
  have i:0<2^k:=by positivity
  rw[pow_succ];omega
 unfold hasseD at c
 rw[e,u2a _ _ (k+1) _ f.le,ite_eq_right f.ne,add_zero,
  u2a _ _ k _ le_rfl,ite_eq_left rfl] at c
 have ht:T.derivative=1:=by simp[T]
 rw[ht,one_pow,one_mul,mul_left_comm E,mul_assoc (A^_),← mul_add] at c
 have j:=(mul_eq_zero.mp c).resolve_left l
 have i:2^k≠0:=by positivity
 have p:=congrArg (eval x) j
 simp[T,eval_mul,eval_pow,eval_add,eval_sub,zero_pow i,o,m] at p
lemma uAV1 (x:F)(J E:F[X])(b:J≠0)(c:E.eval x≠0)(k:ℕ)(a: ∀ i:ℕ,i<k→hasseD (2^i) J E=0):
  2^k∣J.rootMultiplicity x:=by
 induction k with
 | zero=> simp
 | succ k ih=> exact u7w x J E b c k (ih fun i hi=> a i (by omega)) (a k (by omega))
lemma u0x (x:F)(U:F[X])(n i:ℕ):
  (X-C x)^(n-i)∣hasseDeriv i ((X-C x)^n*U):=by
 induction n generalizing i with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ',mul_assoc]
  cases i with
  | zero=> simp only[Nat.sub_zero,hasseDeriv_zero,LinearMap.id_apply,← mul_assoc,← pow_succ'];exact dvd_mul_right _ _
  | succ i=>
   rw[hasseDeriv_mul]
   apply Finset.dvd_sum
   rintro ⟨a,b⟩ hab
   have h:a+b=i+1:=Finset.mem_antidiagonal.mp hab
   change (X-C x)^(n+1-(i+1))∣hasseDeriv a (X-C x)*hasseDeriv b ((X-C x)^n*U)
   rcases a with _|(_|a)
   ·have c:b=i+1:=by omega
    rw[hasseDeriv_zero,LinearMap.id_apply,c]
    apply dvd_trans (pow_dvd_pow _ (show n+1-(i+1)≤n-(i+1)+1 by omega))
    rw[pow_succ']
    exact mul_dvd_mul dvd_rfl (ih _)
   ·have c:b=i:=by omega
    rw[c,Nat.succ_sub_succ_eq_sub]
    exact dvd_mul_of_dvd_right (ih _) _
   ·rw[map_sub,hasseDeriv_X _ (by omega),hasseDeriv_C _ _ (by omega)]
    simp
lemma uCcv (x:F)(J E:F[X])(i:ℕ)(b:hasseD i J E≠0):
  J.rootMultiplicity x≤(hasseD i J E).rootMultiplicity x+i:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff b).mpr
 obtain ⟨U,hu⟩:=pow_rootMultiplicity_dvd J x
 apply dvd_add
 ·apply dvd_mul_of_dvd_right
  have a:=u0x x U (J.rootMultiplicity x) i
  rwa [←hu] at a
 ·exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd J x)) _
end CharTwoHasse
end ProximityPrize.SubmissionBinaryLower.ufC
section
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
lemma uD18 {F:Type*} [Field F] [CharP F 2](x:F)(A B D:F[X])(d:A≠0)(a:A=B+D)(f:A.rootMultiplicity x<B.rootMultiplicity x):
  D≠0∧A.rootMultiplicity x=D.rootMultiplicity x:=by
 have b:D=A+B:=by
  rw[a,add_comm B,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h:=rootMultiplicity_add (p:=B) (q:=D) x (by rw[←a];exact d)
 rw[←a] at h
 have c:D≠0:=by
  intro e;rw[e,add_zero] at a;exact f.ne (congrArg (fun P:F[X]=> P.rootMultiplicity x) a)
 have h2:=rootMultiplicity_add (p:=A) (q:=B) x (by rw[←b];exact c)
 rw[←b] at h2;exact ⟨c,by omega⟩
lemma uD14 {F:Type*} [Field F] [CharP F 2](x μ:F)(a c d v W M:F[X])(i:μ≠0)(b:a≠0)(f:c≠0)(g:d≠0)(l:W≠0)(k:M≠0)(o:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))(p:a.rootMultiplicity x+c.rootMultiplicity x<W.rootMultiplicity x+M.rootMultiplicity x):
  (c.rootMultiplicity x) % 4=(a.rootMultiplicity x) % 4:=by
 have m:=C_ne_zero.mpr i;have j:d^4≠0:=pow_ne_zero 4 g;have n:=mul_ne_zero m (mul_ne_zero (mul_ne_zero b f) j);have e:=rootMultiplicity_mul (x:=x) n
 rw[u08 _ i,zero_add,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero b f) j),
   rootMultiplicity_mul (mul_ne_zero b f),uiK _ g] at e
 have h:=rootMultiplicity_mul (x:=x) (mul_ne_zero (mul_ne_zero l k) j);rw[rootMultiplicity_mul (mul_ne_zero l k),uiK _ g] at h;obtain ⟨vn4,hv⟩:=uD18 x _ _ _ n o (by rw[e,h];omega)
 have vn:v≠0:=by
  intro z;apply vn4;rw[z,zero_pow (by decide),mul_zero,mul_zero]
 rw[e,rootMultiplicity_mul vn4,u08 _ i,zero_add,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 4 vn)),
  uiK _ b,uiK _ vn] at hv
 omega
noncomputable def uhp {F:Type*} [Field F](s:Finset F):F[X]:=
 ∏ x∈s,(X-C x)
lemma ulM {F:Type*} [Field F](s:Finset F):
  uhp s≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=> X_sub_C_ne_zero _
lemma urI {F:Type*} [Field F](s:Finset F):
  (uhp s).natDegree=s.card:=
 natDegree_finsetProd_X_sub_C_eq_card s (fun a=> a)
lemma uqa {F:Type*} [Field F](s:Finset F)(x:F):
  (uhp s).rootMultiplicity x=if x∈s then 1 else 0:=by
 induction s using Finset.induction_on with
 | empty=> simp[uhp]
 | @insert a s ha ih=>
  have h:uhp (insert a s)=(X-C a)*uhp s:=Finset.prod_insert ha
  rw[h,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) (ulM s)),ih,
   rootMultiplicity_X_sub_C]
  by_cases he:x=a
  ·simp[he,ha]
  ·simp[he]
lemma uAX8 {F:Type*} [Field F] [IsAlgClosed F] {p q:F[X]}(b:p≠0)(c:q≠0)(a: ∀ x:F,p.rootMultiplicity x≤q.rootMultiplicity x):p∣q:=by
 apply ((IsAlgClosed.splits p).dvd_iff_roots_le_roots b c).mpr;rw[Multiset.le_iff_count];intro x;rw[count_roots,count_roots];exact a x
lemma u9K {F:Type*} [Field F] [CharP F 2](a c M W e V Z₀ b H:F[X])(o:e=a*V^4+c*W^4)(j:(a*c).derivative=W)(i:e*Z₀^12*b^7=a*M^11*H):
  a^2*M^10*(M*(H*b)).derivative=W^5*Z₀^12*b^8:=by
 have g:(a*e).derivative=W^5:=by
  rw[show a*e=a^2*V^4+a*c*W^4 by rw[o];ring,
    derivative_add,derivative_mul,derivative_mul,ur4,
    uAD3,uAD3,j]
  ring
 have h:a^2*M^10*(M*(H*b))=a*e*Z₀^12*b^8:=by
  linear_combination -(a*b)*i
 have f: ∀ (P:F[X]) (k:ℕ),(P^(2*k)).derivative=0:=by
  intro P k;rw[mul_comm,pow_mul,ur4]
 have n:(Z₀^12).derivative=0:=f Z₀ 6;have m:(b^8).derivative=0:=f b 4;have l:(M^10).derivative=0:=f M 5;have d:=congrArg derivative h;rw[derivative_mul,derivative_mul,ur4,l] at d
 conv_rhs at d=> rw[derivative_mul,derivative_mul,g,n,m]
 simpa only [zero_mul,mul_zero,zero_add,add_zero] using d
end
section
def uACn (A m:ℕ):Prop:=
 0<A∧∃ w:ℕ,A≤w∧m+2*A+2=5*w ∧
  w % 4=(2*A+2) % 4∧(A<w→A % 4=1)
def uACo (A m:ℕ):Prop:=
 m≤3*A∨(4∣A∧∃ q:ℕ,m=3*A+20*q)
lemma uAQH {F:Type*} [Field F](p:F[X])(x:F)(f:p≠0)(h1:p.rootMultiplicity x=1):
  p.derivative.eval x≠0:=by
 have a:(X-C x)^1∣p:=h1 ▸ pow_rootMultiplicity_dvd p x;rw[pow_one] at a;rcases a with ⟨q,hq⟩
 have d:q.eval x≠0:=by
  intro e;have b:X-C x∣q:=dvd_iff_isRoot.mpr e
  have h2:(X-C x)^2∣p:=by
   rw[hq,sq];exact mul_dvd_mul_left _ b
  have g:=(Polynomial.le_rootMultiplicity_iff f).mpr h2;omega
 have c:p.derivative.eval x≠0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact d
 exact c
end
end ProximityPrize.SubmissionBinaryLower.umy
end
end
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma u1L {D:ubN}(S:ubh D)(b:D.gj 1=0)(R T:E)(q:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(y:K)(x:L):
  let A:=((D.gj 2).map ι).rootMultiplicity x
  let T₀:=((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x
  let u:=(Ndom.map ι).rootMultiplicity x
  w % 4=(2*A+2*u) % 4 ∧
  A+T₀-1≤w∧(A+T₀=1→w=0) ∧
  (A+T₀<w+u→T₀ % 4=A % 4):=by
 obtain ⟨μ,d,r,hμn,hdn,hrn,hWform,hcy⟩:=u9L S b R T q
 have g:(D.gj 2*D.gj 0).derivative≠0:=(uoi S b 0).2.2.1
 have a: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have o: ∀ x:L,
   ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
    (2*((D.gj 2).map ι).rootMultiplicity x+2*(Ndom.map ι).rootMultiplicity x) % 4:=by
  intro x
  have n:=congrArg (Polynomial.map ι) hWform
  simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at n
  have m:=congrArg (fun p:L[X]=> p.rootMultiplicity x) n
  have s:(D.gj 2*D.gj 0).derivative.map ι≠0:=a _ g
  have aa:(d.map ι)^4≠0:=pow_ne_zero 4 (a d hdn)
  have k:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
  have e:C (ι μ)≠0:=C_ne_zero.mpr k
  have c:((D.gj 2).map ι)^2≠0:=pow_ne_zero 2 (a _ D.ucc)
  have j:(Ndom.map ι)^2≠0:=pow_ne_zero 2 (a Ndom Ndom_ne_zero)
  have ac:(r.map ι)^4≠0:=pow_ne_zero 4 (a r hrn)
  rw[rootMultiplicity_mul (mul_ne_zero s aa),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero e c) j) ac),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero e c) j),
   rootMultiplicity_mul (mul_ne_zero e c),
   uiK _ (a d hdn),
   uiK _ (a _ D.ucc),
   uiK _ (a Ndom Ndom_ne_zero),
   uiK _ (a r hrn),
   u08 _ k,zero_add] at m
  clear*-m;omega
 have h: ∀ (y:K) (x:L),
   ((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x-1 ≤
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x ∧
   (((D.gj 2).map ι).rootMultiplicity x +
    ((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x=1 →
    ((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x=0):=by
  intro y x
  have ad:=(uoi S b y).2.1
  have l:=(uoi S b y).2.2.2.1
  have t:(D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι≠0:=
   a _ (mul_ne_zero D.ucc l)
  have i:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).rootMultiplicity x =
    ((D.gj 2).map ι).rootMultiplicity x+((D.gj 0+D.gj 2*C (y^4)).map ι).rootMultiplicity x:=by
   rw[Polynomial.map_mul,
    rootMultiplicity_mul (mul_ne_zero (a _ D.ucc) (a _ l))]
  have f:((D.gj 2*(D.gj 0+D.gj 2*C (y^4))).map ι).derivative =
    (D.gj 2*D.gj 0).derivative.map ι:=by
   rw[derivative_map,ad]
  refine ⟨?_,?_⟩
  ·rw[← i,← f]
   exact uBE3 _ x (f.symm ▸ a _ g)
  ·intro h1
   rw[← f]
   exact uAlQ _ x t (i.trans h1)
 dsimp only
 refine ⟨o x,(h y x).1,(h y x).2,?_⟩
 obtain ⟨d₀,v,dn,eq⟩:=hcy y
 have em:=congrArg (Polynomial.map ι) eq
 conv_rhs at em=> rw[Polynomial.map_add]
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at em
 have ab:ι μ≠0:=fun z=> hμn (ι.injective (z.trans (map_zero ι).symm))
 exact uD14 x _ _ _ _ _ _ _ ab (a _ D.ucc)
  (a _ (uoi S b y).2.2.2.1)
  (a _ dn) (a _ g) (a _ Ndom_ne_zero) em
noncomputable def ufu:I ↪ L:=⟨fun i=> ι (BinaryIRSProfile.domain i),
  fun _ _ e=> BinaryIRSProfile.domain.injective (ι.injective e)⟩
noncomputable def ufV (D:ubN)(k:ℕ):Finset L:=
 (Finset.univ.filter fun i=> D.k i=k).map ufu
lemma utL (D:ubN)(k:ℕ)(i:I):
  ufu i∈ufV D k↔D.k i=k:=by
 simp only[ufV,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
  ufu.injective.eq_iff,exists_eq_right]
lemma u3S (D:ubN):(ufV D 0).card=D.n0:=by
 unfold ufV ubN.n0;rw[Finset.card_map]
lemma utz (D:ubN):(ufV D 1).card=D.n1:=by
 unfold ufV ubN.n1;rw[Finset.card_map]
lemma z43_M:(Ndom.map ι).natDegree=2097152:=by
 rw[natDegree_map_eq_of_injective ι.injective];exact udu
private lemma uCS3 (p:K[X])(h:ubl.IsLinearized p):
  ∀ i,(p.map ι).coeff i≠0 → ∃ k:ℕ,i=2^k:=by
 intro i hi;apply h i;intro z;exact hi (by rw[coeff_map,z,map_zero])
lemma uBQW: ∀ i,(Ndom.map ι).coeff i≠0 → ∃ k:ℕ,i=2^k:=by
 have h:=(ubl.uzT 21 le_rfl).1;rw[ubl.upX] at h;exact uCS3 Ndom h
lemma uD16 (A c w f:ℕ)(b:w % 4=(2*A) % 4)(i:A+c-1≤w)(h1:A+c=1→w=0)(j:A+c<w→c % 4=A % 4)(g:min (5*A) (min (A+4*c) (c+4*w))≤f):
  A≤f∧(A=f → ∀ m,2*A+m=5*w→uACo A m):=by
 refine ⟨(uApF _ _ _ i b h1).trans g,?_⟩
 intro k m hm
 by_cases a:w≤A
 ·exact Or.inl (by clear*-a hm;omega)
 right
 have e:4∣A:=by
  by_cases h:A=0
  ·clear*-h;omega
  have d:c=0:=by clear*-h g k a;omega
  have l:=j (by clear*-d a;omega)
  clear*-d l;omega
 exact ⟨e,(w-A)/4,by clear*-e b hm a;omega⟩
lemma uBQX {D:ubN}(S:ubh D)(a:D.gj 1=0)(R T:E)(b:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(x:L)(c: ∀ i,ufu i≠x):
  let A:=((D.gj 2).map ι).rootMultiplicity x;let f:=(D.ResY.map ι).rootMultiplicity x;let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity x
  A≤f∧(A=f → ∀ m,2*A+m=5*w→uACo A m):=by
 have u:=u1L S a R T b 0 x;dsimp only at u;rw[u5P x c,mul_zero,add_zero,add_zero] at u;have l:=uABS S a 0 x 0 0 (by simp) (by simp)
 simp only[mul_zero,add_zero] at l;exact uD16 _ _ _ _ u.1 u.2.1 u.2.2.1 u.2.2.2 l
lemma uD15 (A c w f m:ℕ)(e:w % 4=(2*A+2) % 4)(b:A+c-1≤w)(h1:A+c=1→w=0)(j:A+c<w+1→c % 4=A % 4)(i:1≤c)(l:min (5*A+8) (min (A+4*c) (c+4*w))≤f)(k:f=A+4)(d:2*A+10+m=5*w+8):uACn A m:=by
 have a:c=1:=by clear*-i b l k;omega
 have ha:0<A:=by
  by_contra! h
  have o:=h1 (by clear*-a h;omega)
  clear*-o d;omega
 refine ⟨ha,w,by clear*-b a;omega,by clear*-d;omega,e,?_⟩
 intro g;have n:=j (by clear*-a g;omega)
 clear*-a n;omega
noncomputable def u1M (D:ubN)(i:I):ℕ:=
 (if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then 1 else 0) +
 (if 3≤D.k i then 16 else 0)
