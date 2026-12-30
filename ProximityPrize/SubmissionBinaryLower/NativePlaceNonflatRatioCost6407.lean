import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section UnitCrossCubic67
namespace ProximityPrize.SubmissionBinaryLower.uAC3
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcS:affineMoments 1048575 2796 12655 2797 = ![3913003,7293837592,0,7648132106112604,0xde99afff736b3333,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2796 12655 12655 = ![31480900,220269628330,0,0x334913f9f69463a,0x6b164349292f51d5e5,0,0,0]:=udB_m uDcS (by decide +kernel)
private lemma ulY:affineMoments 1048575 2796 12655 12656 = ![31483696,220305011710,0,0x334b2fe2251be94,0x6b1cc761d271273eeb,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2796 12655 15452 = ![35392504,273415939944,3644962994,0x3fa8d7749017918,0x943ac8c7c39dce38c0,0x2e9667b01c3c1d699,51223575706480,5096569017410]:=udB_t ulY (by decide +kernel)
private lemma uBfE:affineMoments 1048575 2795 12651 2796 = ![3910206,7286017180,0,7639931821509910,0xde483b1b71614aab,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2795 12651 12652 = ![31462654,220087351772,0,0x333e36a8fbdf696,0x6af900392c5770d2eb,0,0,0]:=udB_m uBfE (by decide +kernel)
private lemma ulT:affineMoments 1048575 2795 12651 15446 = ![35368666,273143363770,3641054186,0x3f98984716ae9c0,0x9408c468d73f5c130a,0x2e85ccea77a169391,51152259507316,5089283000230]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2795 12651 15447 = ![35368666,273143363770,3641054186,0x3f98984716ae9c0,0x9408c468d73f5c130a,0x2e85ccea77a169391,51152259507316,5089283000230]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,893,11175566079,147,141,427944,9172602464,(if q=1 then 20346071391 else 36106939086),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4223 23839 25668873059 233485624 q (647081080*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4e:rankKerD 4223 2796=37014041420/\localMoment 4223 2796=0x820737fb4b95:=
 ubt.ubs' (by decide +kernel)
lemma uA4d:rankKerD 4223 2795=37004103566/\localMoment 4223 2795=0x81faadbf4385:=
 ubt.ubs' (by decide +kernel)
lemma uA4f:rankKerD 4224 2796=37033756046/\localMoment 4224 2796=0x821e72d4b953:=
 ubt.ubs' (by decide +kernel)
lemma uA4c:rankKerD 4222 2795=36984400183/\localMoment 4222 2795=0x81e377d6cb05:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC3
namespace ProximityPrize.SubmissionBinaryLower.uAC3
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def ugzCfg:UgZCore.Cfg :=
  ⟨4223,2796,1205,1406,1,12655,23839,25668873059,233485624,646963648,647081080,0x52619e72dbac8000,true,146054550680,3,
   ⟨true,893,11175566079,147,141,427944,9172602464,20346071391,0,0⟩,⟨true,893,11175566079,147,141,427944,9172602464,36106939086,0,0⟩,
   35392504,273415939944,3644962994,0x3fa8d7749017918,0x943ac8c7c39dce38c0,0x2e9667b01c3c1d699,51223575706480,5096569017410,
   35368666,273143363770,3641054186,0x3f98984716ae9c0,0x9408c468d73f5c130a,0x2e85ccea77a169391,51152259507316,5089283000230,
   37014041420,0x820737fb4b95,37004103566,0x81faadbf4385,36984400183,0x81e377d6cb05,37033756046,0x821e72d4b953,36984400183,0x81e377d6cb05,64827383880,300721532069327,64756309061,300281916595545,70257095571,335086288404049,70154559361,334432536141345⟩
def affineWeight (n₀ n₁ n₃ E:ℤ) : ℤ:=(17505710839:ℤ) + (-2400) * (n₀ + n₁) + (414) * n₃ + (-2398) * E
abbrev rawMargin:=ugzCfg.rawMargin
abbrev udx:=ugzCfg.udx
private lemma _cert:UgZCore.Cert ugzCfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
lemma ugzAw:ugzCfg.checkAW 16201532325 2796 16196289450 2795 17526006679 (-2410) 402 (-2408) = true:=by decide +kernel
lemma ugzRm10:ugzCfg.checkRM 1 5 0 (-0x15f7cff8161fa156a44) 0x514b07502b095e 0xb51fc3a51ec7d0 0x5a8c9c31c47b08 (-0x5a78b8d9cfbcde) 1862959563512 (-0x8fbeef6da8f5e) = true:=by decide +kernel
lemma ugzRm11:ugzCfg.checkRM 1 42 0 (-0x15f876b42fe903a4146) 0x514b07022ac3dc 0xb520142dd966a2 0x5a8ced11672f00 (-0x5a774ab043ba52) 2209727986492 (-0x8fc0e54bb7030) = true:=by decide +kernel
lemma ugzRm12:ugzCfg.checkRM 1 42 37 (-0x15f8dffccb25a2b2d20) 0x514ae7a449e30a 0xb5206554f40eb2 0x5a8d3e3881d710 (-0x5a775839a7c6a2) 2557987144060 (-0x8fbcf905adda4) = true:=by decide +kernel
lemma ugzRm20:ugzCfg.checkRM 2 10 0 (-0x2bef9fef9a6a291e10a) 0xa2960e9e3a63e2 0x16a3f87458b21f2 0xb51938612fd510 (-0xb4f171b146dc4a) 3725919124204 (-5057607148075508) = true:=by decide +kernel
lemma ugzRm21:ugzCfg.checkRM 2 84 0 (-0x2bf0ed67cdfcedb8f0e) 0xa2960e0239d8de 0x16a402857005f96 0xb519da20753d00 (-0xb4ee955e2ed732) 4419455970164 (-5057876586085272) = true:=by decide +kernel
lemma ugzRm22:ugzCfg.checkRM 2 84 74 (-0x2bf1bff904762bd66c2) 0xa295cf4678173a 0x16a40caa535afb6 0xb51a7c6eaa8d20 (-0xb4eeb070f6efd2) 5115974285300 (-5057337420813952) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(i:0<=n₃)(g:0<=E)(j:0<=tau)(b:t+2*(n₀+n₁)<=531401)(f:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(h:tau<=t)(c:2388*(n₀+n₁)+2796*tau<=620832000)(k:284111*1000000<=1000000*t+2221727*n₀+1110712*n₁-1106960*n₃-110208*tau+94*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check ugzAw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{apply UgZCore.aw2_of_check ugzAw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm10];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]};{rw[UgZCore.rawMargin_of_check ugzRm20];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm11];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]};{rw[UgZCore.rawMargin_of_check ugzRm21];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm12];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]};{rw[UgZCore.rawMargin_of_check ugzRm22];linarith only[k,d,e,i,g,j,f,h,upper,a,c,b]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uAC3
end UnitCrossCubic67
section UnitNativePlaceNonflatRatioCost6407
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucB
open ucP ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
local notation "I" => BinaryIRSProfile.Index
lemma uCZi {D:ubN}(q d e:K[X])(m:ℕ)(af:d≠0)(ac:e≠0)(l:IsCoprime d e)(v:rationalOdd (udN D)≠0)(aa:planeMap q=(rationalOdd (udN D)/(planeMap e)^m)*(planeMap d)^m):
  let a:=rationalOdd (udN D)/(planeMap e)^m
  ∃ P:K[X],P≠0/\a=planeMap P/planeMap Ndom /\
   (∀ i:I,2<= D.k i->P.eval (BinaryIRSProfile.domain i)=0) /\
   -((D.n0+D.n1:ℕ):ℤ)<= spatialDegree a:=by
 dsimp only;let a:=rationalOdd (udN D)/(planeMap e)^m;let L:=D.gj 2*D.gj 1;have o:=udu;have r:Ndom≠0:=fun z=> by rw[z,natDegree_zero] at o;omega
 have g (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have ad:=g _ r;have ag:=g _ ac
 obtain ⟨O,On,Oder,Oform⟩:=uBCd L Ndom r
  (rationalOdd (udN D)) v rfl
 have b:=aa;change planeMap q=a*(planeMap d)^m at b
 have j:a=planeMap O/(planeMap Ndom*(planeMap e)^m):=by
  unfold a;rw[Oform,div_div]
 have w:O*d^m=q*Ndom*e^m:=by
  apply IsFractionRing.injective K[X] E;simp only[map_mul,map_pow];rw[j] at b;field_simp at b;linear_combination -b
 have t:e^m∣O*d^m:=by
  rw[w];exact dvd_mul_left _ _
 have cop:IsCoprime (e^m) (d^m):=l.symm.pow_left.pow_right;obtain ⟨P,fac⟩:=cop.dvd_of_dvd_mul_right t;have f:P≠0:=fun z=> On (by rw[fac,z,mul_zero])
 have c:a=planeMap P/planeMap Ndom:=by
  rw[j,fac,map_mul,map_pow];field_simp
 have Pq:P*d^m=q*Ndom:=by
  apply IsFractionRing.injective K[X] E;simp only[map_mul,map_pow];rw[c] at b;field_simp at b;linear_combination -b
 have n (i:I) (hi:2<= D.k i):P.eval (BinaryIRSProfile.domain i)=0:=by
  let x:=BinaryIRSProfile.domain i;have lx:L.eval x=0:=by unfold L;rw[eval_mul,upT i hi,mul_zero]
  have mx:Ndom.eval x=0:=ujw i;have s:=congrArg (eval x) Oder;rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,lx,mx,zero_mul,mul_zero,add_zero] at s;have h:O.eval x=0:=sq_eq_zero_iff.mp s.symm
  by_cases en:e.eval x=0
  .have dn:d.eval x≠0:=by
    rintro dz;obtain ⟨U,V,bez⟩:=l;have q:=congrArg (eval x) bez;rw[eval_add,eval_mul,eval_mul,eval_one,en,dz,mul_zero,mul_zero,add_zero] at q;exact zero_ne_one q
   have e:=congrArg (eval x) Pq;rw[eval_mul,eval_mul,eval_pow,mx,mul_zero] at e;exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m dn)
  .have e:=congrArg (eval x) fac
   rw[eval_mul,eval_pow,h] at e;exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m en)
 let high:=ugY D
 have ab (i:I) (hi:i∈high):(X-C (BinaryIRSProfile.domain i))^1∣P:=by
  rw[pow_one];exact dvd_iff_isRoot.mpr (n i (Finset.mem_filter.mp hi).2)
 have y:=utE high BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  P f (fun _=> 1) ab
 have ae:D.n2+D.n3<= P.natDegree:=by
  simpa only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,uk0] using y
 refine ⟨P,f,c,n,?_⟩;change -((D.n0+D.n1:ℕ):ℤ)<= spatialDegree a;rw[c,ufz (g _ f) ad,spatialDegree_algebraMap,spatialDegree_algebraMap,o];have eq:=D.n_sum_eq_N;change D.n0+D.n1+D.n2+D.n3=2097152 at eq;omega
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN ucP
open ucB udk ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
structure NativeNonflatRatioData {D:ubN} (S:ubh D) (q:K[X]) where
 num:K[X]
 den:K[X]
 auxiliary:K[X]
 num_ne:num≠0
 den_ne:den≠0
 auxiliary_ne:auxiliary≠0
 numerator_denominator_coprime:IsCoprime num den
 derivative_ne:(num*den).derivative≠0
 wronskian_form:planeMap q=(planeMap auxiliary/planeMap Ndom)*(planeMap num)^2
 auxiliary_high_roots: ∀ i:I,2<= D.k i->auxiliary.eval (BinaryIRSProfile.domain i)=0
 auxiliary_three: ∀ i:I,3<= D.k i->2<=auxiliary.rootMultiplicity (BinaryIRSProfile.domain i)
 auxiliary_degree:spatialDegree (planeMap auxiliary/planeMap Ndom)=
  spatialDegree (rationalOdd (udN D))-2*(den.natDegree:ℤ)
 derivative_degree:2*((num*den).derivative.natDegree:ℤ)+
  spatialDegree (rationalOdd (udN D))<=4*(den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)
 odd_degree:spatialDegree (rationalOdd (udN D))<=(D.W_F:ℤ)-5242874
 plane_excess:5*max 0 (spatialDegree (planeValue S)-1048575)<=
  2*((D.W_F:ℤ)-5242874-spatialDegree (rationalOdd (udN D)))
lemma uCaK {D:ubN}(S:ubh D)(p0:S.P0=0)(bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(q r:K[X])(qn:q≠0)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(j:rationalOdd (udN D)≠0)(ab:E)(af:ab^2=planeMap q/rationalOdd (udN D))(aw:rationalDerivative ab≠0):Nonempty (NativeNonflatRatioData S q):=by
 let f:=udN D;let O:=rationalOdd f;let φ:=spatialDegree O;let t:ℤ:=D.W_F-5242874;let ag:ℤ:=D.n0+D.n1;let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0
 have m (p:K[X]) (pn:p≠0):planeMap p≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have o:=m _ Mn;have y:a*b≠0:=mul_ne_zero D.ucc bn;have ah:f≠0:=div_ne_zero (m _ y) o;have aa:=m _ qn;have s:=ue4.2.1;let lam:=planeMap (C (Ndom.coeff 1));have ad:=m _ (C_ne_zero.mpr s);have aj:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have ai:(planeMap q)^2=lam*f+planeMap Ndom*O^2:=by
  have eq:planeMap (a*b)=planeMap Ndom*f:=by
   unfold f udN a b;field_simp
  rw[<-map_pow,q2,<-ufU];change rationalDerivative (planeMap (a*b))=_;rw[eq,ugO,ufU,ue4.1]
  rfl
 have fw:spatialDegree f<=2*t-2:=by
  have la:=D.uh3 2;have lb:=D.uh3 1;have lo:=D.hWF_lo;change a.natDegree<= D.W_F+1-5242875 at la;change b.natDegree<= D.W_F+1-3145725 at lb;change 5242875<= D.W_F+1 at lo;have ao:(a*b).natDegree=a.natDegree+b.natDegree:=natDegree_mul D.ucc bn;change spatialDegree (planeMap (a*b)/planeMap Ndom)<=_
  rw[ufz (m _ y) o,spatialDegree_algebraMap,spatialDegree_algebraMap,
   udu,ao]
  dsimp only[t];omega
 have az: -ag<=φ:=by
  let w:=(ugY D).map BinaryIRSProfile.domain
  have hw (x:K) (hx:x∈w):(a*b).eval x=0:=by
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx;unfold b;rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have hM (x:K) (hx:x∈w):Ndom.eval x=0:=by
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx;exact ujw i
  have n:=uAcv (a*b) Ndom Mn O j rfl w hw hM;simp only[w,Finset.card_map,uk0,udu] at n;change (((D.n2+D.n3):ℕ):ℤ)<=(2097152:ℤ)+φ at n;have aq:=D.n_sum_eq_N;change D.n0+D.n1+D.n2+D.n3=2097152 at aq;dsimp only[ag];omega
 have ax:(q.natDegree:ℤ)=1048576+φ:=by
  have dom:spatialDegree (lam*f)< spatialDegree (planeMap Ndom*O^2):=by
   rw[uc8 ad ah,aj,zero_add,uc8 o (pow_ne_zero 2 j),
    spatialDegree_algebraMap,udu,udA j,Nat.cast_ofNat]
   change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at width;have lo:=D.hWF_lo;change 5242875<= D.W_F+1 at lo;dsimp only[ag,t] at az fw;change spatialDegree f<2097152+2*φ;omega
  have e:=(usV (mul_ne_zero ad ah) (mul_ne_zero o (pow_ne_zero 2 j)) dom).2
  rw[<-ai,udA aa,spatialDegree_algebraMap,
   uc8 o (pow_ne_zero 2 j),udA j,spatialDegree_algebraMap,udu] at e
  change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*φ at e;omega
 obtain ⟨d,e,en,cop,re⟩:=uASm ab
 have an:d≠0:=by
  intro z;have r:=af;rw[re,z,map_zero,zero_div,zero_pow (by decide)] at r
  exact div_ne_zero aa j r.symm
 have aC:(d*e).derivative≠0:=fun h=> aw (re.symm ▸ (uBVG en).mpr h)
 let l:=O/(planeMap e)^2;have al:l≠0:=div_ne_zero j (pow_ne_zero 2 (m _ en))
 have ae:planeMap q=l*(planeMap d)^2:=by
  rw[re,div_pow] at af;have h:=(div_eq_iff j).mp af.symm;unfold l;rw[h];ring
 obtain ⟨A,An,Af,highRoots,_⟩:=uCZi q d e 2 an en cop j ae;let g:=Ndom*e^4+d^4
 have Yd:g.derivative=C (Ndom.coeff 1)*e^4:=by
  unfold g;rw[derivative_add,derivative_mul,ufG,ufG,ue4.1,mul_zero,add_zero,add_zero]
 have Yn:g≠0:=fun z=> by
  rw[z,derivative_zero] at Yd;exact mul_ne_zero (C_ne_zero.mpr s) (pow_ne_zero 4 en) Yd.symm
 have v:lam*f=l^2*planeMap g:=by
  have aD:l^2*(planeMap e)^4=O^2:=by
   unfold l;field_simp[m _ en]
  rw[ae,mul_pow] at ai;simp only[g,map_add,map_mul,map_pow]
  linear_combination -ai+planeMap Ndom*aD-
   CharTwo.two_eq_zero (R:=E)*planeMap Ndom*l^2*(planeMap e)^4
 have ak:spatialDegree l=φ-2*(e.natDegree:ℤ):=by
  unfold l;rw[ufz j (pow_ne_zero 2 (m _ en)),udA (m _ en),spatialDegree_algebraMap];simp only[φ,O,f,Nat.cast_ofNat]
 have ye:=congrArg spatialDegree v
 rw[uc8 ad ah,aj,zero_add,uc8 (pow_ne_zero 2 al) (m _ Yn),
  udA al,ak,spatialDegree_algebraMap,Nat.cast_ofNat] at ye
 have aG:4*e.natDegree+1<= g.natDegree:=by
  have d:g.derivative≠0:=by rw[Yd];exact mul_ne_zero (C_ne_zero.mpr s) (pow_ne_zero _ en)
  have ld:g.natDegree≠0:=fun z=> d (derivative_of_natDegree_zero z)
  have h:=natDegree_derivative_lt ld;rw[Yd,natDegree_mul (C_ne_zero.mpr s) (pow_ne_zero _ en),natDegree_C,natDegree_pow,zero_add] at h;omega
 have au:φ<= t:=by omega
 obtain ⟨low,w,low0,low4,hd,split⟩:=usP 2 (by decide)
 have aB:=uASE 2 Ndom low w d e g ⟨low0,low4⟩ en hd split rfl;change (d*e).derivative.natDegree<= e.natDegree+g.natDegree/4 at aB;have ar:2*((d*e).derivative.natDegree:ℤ)+φ<=4*(e.natDegree:ℤ)+t:=by omega
 have ap:5*max 0 (spatialDegree (planeValue S)-1048575)<=2*(t-φ):=by
  by_cases z:planeValue S=0
  .simp[z,spatialDegree]
   omega
  have Rn:planeMap r≠0:=by
   have ac:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) o
    (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
   rw[ac];exact mul_ne_zero aa (pow_ne_zero 2 z)
  have e:=uy7 S 1 0;rw[<-r2,map_pow] at e;let product:=b*((D.Pj 0).comp (X^2))+c*((D.Pj 1).comp (X^2));change (planeMap r)^2*planeValue S=planeMap product at e;have am:=congrArg spatialDegree e
  have ac:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) o
   (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
  rw[uc8 (pow_ne_zero 2 Rn) z,udA Rn,ac,
   uc8 aa (pow_ne_zero 2 z),udA z,spatialDegree_algebraMap,
   spatialDegree_algebraMap,ax] at am
  have pb:=D.ulA 1;have pc:=D.ulA 0;have lb:=D.uh3 1;have lc:=D.uh3 0;change 2*(D.Pj 1).natDegree<= D.W_F-2097150 at pb;change 2*(D.Pj 0).natDegree<= D.W_F at pc;change b.natDegree<= D.W_F+1-3145725 at lb;change c.natDegree<= D.W_F+1-1048575 at lc
  have aF:(product.natDegree:ℤ)<=7340024+2*t:=by
   unfold product;have le:=natDegree_add_le (b*(D.Pj 0).comp (X^2)) (c*(D.Pj 1).comp (X^2));have aE:=natDegree_mul_le (p:=b) (q:=(D.Pj 0).comp (X^2));have aA:=natDegree_mul_le (p:=c) (q:=(D.Pj 1).comp (X^2));rw[ujX] at aE aA;have low:=D.hWF_lo;change 5242875<= D.W_F+1 at low;dsimp only[t];omega
  norm_num only[Nat.cast_ofNat] at am;omega
 have ay (i:I) (hi:3<=D.k i):2<=A.rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  have aH:3<=b.rootMultiplicity x:=by
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i);change 2*D.k i-3<=b.rootMultiplicity x at h;omega
  have mx:Ndom.eval x=0:=ujw i;have lo:0<Ndom.rootMultiplicity x:=(rootMultiplicity_pos Mn).mpr mx
  have yl:g.rootMultiplicity x<=1:=by
   by_cases hy:g.eval x=0
   .have dx:d.eval x=0:=by
     simp only[g,eval_add,eval_mul,eval_pow,mx,zero_mul,zero_add] at hy;exact eq_zero_of_pow_eq_zero hy
    have ex:e.eval x≠0:=by
     intro ex;obtain ⟨B,G,bez⟩:=cop;have h:=congrArg (eval x) bez;rw[eval_add,eval_mul,eval_mul,eval_one,dx,ex,mul_zero,mul_zero,add_zero] at h;exact zero_ne_one h
    have nd:g.derivative.eval x≠0:=by
     rw[Yd,eval_mul,eval_C,eval_pow];exact mul_ne_zero s (pow_ne_zero _ ex)
    have nn:g.derivative≠0:=fun h=>nd (by rw[h,eval_zero])
    have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero g x nn;rw[rootMultiplicity_eq_zero nd] at h;omega
   .rw[rootMultiplicity_eq_zero hy];omega
  have av:C (Ndom.coeff 1)*(a*b)*Ndom=A^2*g:=by
   apply IsFractionRing.injective K[X] E;change lam*(planeMap (a*b)/planeMap Ndom)=l^2*planeMap g at v;change planeMap (C (Ndom.coeff 1)*(a*b)*Ndom)=planeMap (A^2*g);change l=planeMap A/planeMap Ndom at Af;rw[Af] at v;unfold lam at v;simp only[map_mul,map_pow] at v ⊢;field_simp [o] at v;linear_combination v
  have eq:=congrArg (rootMultiplicity x) av
  rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr s) y) Mn),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr s) y),rootMultiplicity_mul y,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 An) Yn),pow_two,
   rootMultiplicity_mul (mul_ne_zero An An)] at eq
  change 2<=A.rootMultiplicity x;omega
 exact ⟨⟨d,e,A,an,en,An,cop,aC,by rw[ae,<-Af],highRoots,ay,by rw[<-Af];exact ak,
  ar,au,ap⟩⟩
end
section
open Polynomial ubY ubY.ubN ucP ujA
open ucB ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
local notation (priority := high) "X" => Polynomial.X
private lemma uAuR {F:Type*} [Field F] {a b:F[X]}(c:IsCoprime a b) {x:F}(f:b.eval x=0):a.eval x≠0:=by intro d;obtain ⟨u,v,h⟩:=c;have e:=congrArg (eval x) h;rw[eval_add,eval_mul,eval_mul,eval_one,d,f,mul_zero,mul_zero,add_zero] at e;exact zero_ne_one e
private lemma uA8O (i:I):Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4;have a:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:Ndom≠0:=fun z=> a (by rw[z,derivative_zero])
 have p:=(rootMultiplicity_pos b).mpr (ujw i);have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) a;rw[line,rootMultiplicity_C] at d;omega
noncomputable def u4v (D:ubN)(n d:K[X]):Finset I:=
 (ugY D).filter fun i=> n.eval (BinaryIRSProfile.domain i)≠D.y i*d.eval (BinaryIRSProfile.domain i)
private lemma uAzt {D:ubN}(S:ubh D)(p q r n d:K[X])(bn:D.gj 1≠0)(qn:q≠0)(f:d≠0)(af:planeValue S=planeMap n/planeMap d)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(ad:planeMap r=planeMap q*(planeValue S)^2)(i:I)(hi:2<= D.k i)(o:D.k i<=4)(ae:i∈u4v D n d):
  5*((d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)+1)+4*((D.k i:ℤ)-2)<=
    2*(q.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 let x:=BinaryIRSProfile.domain i;let v:=planeValue S;let B:=D.gj 1;let n₀:=n+d*C (D.y i)
 have b (P:K[X]) (Pn:P≠0):planeMap P≠0:=fun z=> Pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have aa:=(Finset.mem_filter.mp ae).2
 have l:n₀.eval x≠0:=by
  intro z;unfold n₀ at z;rw[eval_add,eval_mul,eval_C] at z;exact aa ((eq_neg_of_add_eq_zero_left z).trans (by rw[CharTwo.neg_eq,mul_comm]))
 have m:n₀≠0:=fun z=> l (by simp[z])
 let a:=v+planeMap (C (D.y i))
 have j:a=planeMap n₀/planeMap d:=by
  unfold a v n₀;rw[af,map_add,map_mul];have:=b _ f;field_simp<;>ring
 have c:a≠0:=j.symm ▸ div_ne_zero (b _ m) (b _ f)
 have g:ord x a=-(d.rootMultiplicity x:ℤ):=by
  rw[j,uo4 _ m f,rootMultiplicity_eq_zero l,Nat.cast_zero,zero_sub]
 let y:=C (D.y i);let δ:=S.p.comp (X^2);let U:=S.R+δ*y;let h:=D.f1.eval y;let R:=r+q*y^2
 have unshifted:planeMap R=planeMap q*a^2:=by
  simp only[R,a,map_add,map_mul,map_pow,add_pow_char _ _ 2];rw[ad];dsimp only[v,y];ring
 have rn:R≠0:=fun e=> mul_ne_zero (b _ qn) (pow_ne_zero 2 c) (by rw[<-unshifted,e,map_zero])
 have t:R^2=(B*h).derivative:=(urZ p q r y p2 q2 r2).2;have hn:h≠0:=fun z=> pow_ne_zero 2 rn (by rw[t,z,mul_zero,derivative_zero])
 have δn:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have w:a=planeMap U/planeMap δ:=by
  have:=b _ δn;unfold a U v planeValue y;simp only[map_add,map_mul];change planeMap S.R/planeMap δ+planeMap (C (D.y i))=_;field_simp<;>ring
 have un:U≠0:=fun z=> c (by rw[w,z,map_zero,zero_div])
 have s:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨hc,hb,_⟩:=u0q S i o y derivative_C s;have cr:=uw6 x B h U δ R (2*D.k i-2) (2*D.k i) un δn rn t hb hc
 change min ((B.rootMultiplicity x:ℤ)+((2*D.k i:ℕ):ℤ))
  ((h.rootMultiplicity x:ℤ)+((2*D.k i-2:ℕ):ℤ))<=
   2*(R.rootMultiplicity x:ℤ)+ord x (planeMap U/planeMap δ) at cr
 rw[<-w,g] at cr;have ac:=(le_rootMultiplicity_iff hn).mpr (uAGh i o y s);have ab:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i);change 2*D.k i-1<= h.rootMultiplicity x at ac;change 2*D.k i-3<= B.rootMultiplicity x at ab;have ro:=congrArg (ord x) unshifted;rw[ord_algebraMap,ord_mul _ (b _ qn) (pow_ne_zero 2 c),ord_pow _ c,ord_algebraMap,g] at ro;change 5*((d.rootMultiplicity x:ℤ)+1)+4*((D.k i:ℤ)-2)<=2*(q.rootMultiplicity x:ℤ);omega
private lemma pole_price {D:ubN}(S:ubh D)(q r n d:K[X])(qn:q≠0)(dn:d≠0)(ac:IsCoprime n d)(ab:planeValue S=planeMap n/planeMap d)(r2:r^2=(D.gj 1*D.gj 0).derivative)(w:planeMap r=planeMap q*(planeValue S)^2)(x:L):
  5*((d.map jK).rootMultiplicity x:ℤ)<=2*((q.map jK).rootMultiplicity x:ℤ):=by
 let a:=d.map jK;let n₀:=n.map jK;let b:=q.map jK;let c:=r.map jK;let v:=extend jK (planeValue S);change 5*(a.rootMultiplicity x:ℤ)<=2*(b.rootMultiplicity x:ℤ)
 by_cases h:a.rootMultiplicity x=0
 .rw[h];omega
 have g:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr dn;have y:=(rootMultiplicity_pos g).mp (Nat.pos_of_ne_zero h);have j:n₀.eval x≠0:=uAuR (ac.map (mapRingHom jK)) y;have t:n₀≠0:=fun z=> j (by simp[z])
 have i (p:L[X]) (pn:p≠0):J p≠0:=fun z=> pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have m:v=J n₀/J a:=by
  simpa only[v,n₀,a,map_div₀,extend_algebraMap] using congrArg (extend jK) ab
 have f:v≠0:=m.symm ▸ div_ne_zero (i _ t) (i _ g)
 have aa:ord x v=-(a.rootMultiplicity x:ℤ):=by
  rw[m,uo4 _ t g,rootMultiplicity_eq_zero j,Nat.cast_zero,zero_sub]
 have l:J c=J b*v^2:=by
  simpa only[c,b,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) w
 have o:J b≠0:=i _ ((Polynomial.map_ne_zero_iff (jK).injective).mpr qn);have s:J c≠0:=l ▸ mul_ne_zero o (pow_ne_zero 2 f);have e:=uy7 S 1 0;rw[<-r2,map_pow] at e;have eq:=congrArg (extend jK) e;simp only[map_mul,map_pow,extend_algebraMap] at eq;have k:=congrArg (ord x) eq;change ord x ((J c)^2*v)=ord x (J _) at k
 rw[ord_mul _ (pow_ne_zero 2 s) f,ord_pow _ s,l,ord_mul _ o (pow_ne_zero 2 f),
  ord_pow _ f,ord_algebraMap,ord_algebraMap,aa] at k
 omega
private lemma uBl3 (c b d tau a:ℤ)(j:0<= tau)(i:0<= a)(g:b=d+2*tau)(f:5*c<=2*b)(e:0< tau-> tau-1<= a):
  c<= max 0 d+a:=by by_cases h:0< tau;{have:=e h;omega};{omega}
lemma uCaJ {D:ubN}(S:ubh D)(o:K[X])(data:NativeNonflatRatioData S o)(bn:D.gj 1≠0)(qn:o≠0)(p r n d:K[X])(dn:d≠0)(al:IsCoprime n d)(ag:planeValue S=planeMap n/planeMap d)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:o^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(ad:planeMap r=planeMap o*(planeValue S)^2)(ae: ∀ i,D.k i<=3):
  ((d.natDegree+(u4v D n d).card+D.n3:ℕ):ℤ)+max 0 (spatialDegree (planeValue S)-1048575)<=
   (D.W_F:ℤ)-5242874+((D.n0+D.n1:ℕ):ℤ):=by
 let a:=uh4;let q:=(u4v D n d).map a;let ab:=d.map jK;let g:=o.map jK;let b:=data.num.map jK;let aa:=data.den.map jK;let v:=data.auxiliary.map jK;let s:=Ndom.map jK;let aux:=J v/J s;let m:=(b*aa).derivative;let w:=(Finset.univ.filter fun i:I=>D.k i=3).map a
 let l:=ab.roots.toFinset∪(q∪w);let t:=((Finset.univ:Finset I)\ugY D).map a;have c (p:K[X]) (pn:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have ac (p:L[X]) (pn:p≠0):J p≠0:=fun z=> pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have Mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have df:m=((data.num*data.den).derivative).map jK:=by
  unfold m b aa;rw[<-Polynomial.map_mul,derivative_map]
 have aw:m≠0:=df.symm ▸ c _ data.derivative_ne
 have qf:J g=aux*(J b)^2:=by
  simpa only[g,aux,v,s,b,map_pow,map_mul,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.wronskian_form
 have ane:aux≠0:=div_ne_zero (ac _ (c _ data.auxiliary_ne)) (ac _ (c _ Mn))
 have ak (x:L):(g.rootMultiplicity x:ℤ)=ord x aux+2*(b.rootMultiplicity x:ℤ):=by
  have e:=congrArg (ord x) qf
  rw[ord_algebraMap,ord_mul _ ane (pow_ne_zero 2 (ac _ (c _ data.num_ne))),
   ord_pow _ (ac _ (c _ data.num_ne)),ord_algebraMap] at e
  norm_num only[Nat.cast_ofNat] at e;exact e
 have ai (x:L) (h:0<(b.rootMultiplicity x:ℤ)):
   (b.rootMultiplicity x:ℤ)-1<= m.rootMultiplicity x:=by
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (b*aa) x aw;rw[rootMultiplicity_mul (mul_ne_zero (c _ data.num_ne) (c _ data.den_ne))] at e;change b.rootMultiplicity x+aa.rootMultiplicity x-1<= m.rootMultiplicity x at e;omega
 let f (x:L):ℤ:=(ab.rootMultiplicity x:ℤ)+(if x∈q then 1 else 0)
 have an (x:L):5*f x<=2*(g.rootMultiplicity x:ℤ):=by
  unfold f;split_ifs with h
  .obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
   have nh:=(Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2;have e:=uAzt S p o r n d bn qn dn ag p2 q2 r2 ad i nh (by have:=ae i;omega) hi
   change 5*((((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+1)<=
    2*((g.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
   unfold g;simp only[<-eq_rootMultiplicity_map (jK).injective];omega
  .have e:=pole_price S o r n d qn dn al ag r2 ad x
   simp only[add_zero];exact e
 have ax (x:L) (_:x∈l):f x+(if x∈w then (1:ℤ) else 0)<=
   (ord x aux).toNat+(m.rootMultiplicity x:ℤ):=by
  by_cases ht:x∈w
  .rw[if_pos ht]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ht;have hk:3<=D.k i:=le_of_eq (Finset.mem_filter.mp hi).2.symm
   have ha:1<=ord (a i) aux:=by
    unfold aux;rw[uo4 _ (c _ data.auxiliary_ne) (c _ Mn)]
    change 1<= ((v.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-
     (s.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
    unfold v s;simp only[<-eq_rootMultiplicity_map (jK).injective];rw[uA8O i];have h:=data.auxiliary_three i hk;omega
   have aG:5*f (a i)+4<=2*(g.rootMultiplicity (a i):ℤ)\/f (a i)=0:=by
    have az:i∈ugY D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    by_cases hm:i∈u4v D n d
    .left
     have af:a i∈q:=Finset.mem_map.mpr ⟨i,hm,rfl⟩
     have h:=uAzt S p o r n d bn qn dn ag p2 q2 r2 ad i
       (by omega) (by have:=ae i;omega) hm
     unfold f;rw[if_pos af]
     change 5*(((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)+1)+4<=
      2*((g.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
     unfold g;simp only[<-eq_rootMultiplicity_map (jK).injective];omega
    .right
     have av:a i∉q:=by
      intro h;obtain ⟨j,hj,eq⟩:=Finset.mem_map.mp h;exact hm (a.injective eq ▸ hj)
     have ok:d.eval (BinaryIRSProfile.domain i)≠0:=by
      intro root;have ne:=uAuR al root;apply hm;exact Finset.mem_filter.mpr ⟨az,by rw[root,mul_zero];exact ne⟩
     unfold f;rw[if_neg av,add_zero];change (((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)=0;rw[<-eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero ok,Nat.cast_zero]
   have eq:=ak (a i);have ct:=ai (a i)
   by_cases hp:0<(b.rootMultiplicity (a i):ℤ)
   .have h:=ct hp;omega
   .omega
  .rw[if_neg ht,add_zero]
   have e:=uBl3 (f x) (g.rootMultiplicity x) (ord x aux) (b.rootMultiplicity x)
    (m.rootMultiplicity x) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (ak x) (an x) (ai x)
   omega
 have all:=Finset.sum_le_sum ax;have ds:=ujo ab l Finset.subset_union_left;have aB:ab.natDegree=d.natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have ms:(l.filter (fun x=> x∈q))=q:=by
  ext x
  exact ⟨fun h=> (Finset.mem_filter.mp h).2,
   fun h=> Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ h),h⟩⟩
 have ay:(∑ x∈l,if x∈w then (1:ℤ) else 0)=(D.n3:ℤ):=
  u8w D ae l
   (show w⊆l from Finset.subset_union_right.trans Finset.subset_union_right)
 have aA:(∑ x∈l,f x)=(d.natDegree:ℤ)+q.card:=by
  simp only[f,Finset.sum_add_distrib,<-Nat.cast_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,nsmul_eq_mul,mul_one,ms,ds,aB]
 rw[Finset.sum_add_distrib,aA,ay,Finset.sum_add_distrib,<-Nat.cast_sum,<-Nat.cast_sum] at all;have ar:=uj9 m l;have aq:m.natDegree=(data.num*data.den).derivative.natDegree:=by rw[df,natDegree_map_eq_of_injective (jK).injective]
 have ap (x:L): -(if x∈t then (1:ℤ) else 0)<= ord x aux:=by
  unfold aux;rw[uo4 _ (c _ data.auxiliary_ne) (c _ Mn)]
  by_cases ah: ∃ i:I,jK (BinaryIRSProfile.domain i)=x
  .obtain ⟨i,rfl⟩:=ah
   change -(if a i∈t then (1:ℤ) else 0)<=(v.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)-
    (s.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
   unfold v s;simp only[<-eq_rootMultiplicity_map (jK).injective];rw[uA8O i,Nat.cast_one]
   by_cases hi:2<= D.k i
   .have aD:=(rootMultiplicity_pos data.auxiliary_ne).mpr (data.auxiliary_high_roots i hi)
    split_ifs<;>omega
   .have af:a i∈t:=Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
     fun h=> hi (Finset.mem_filter.mp h).2⟩,rfl⟩
    rw[if_pos af];omega
  .have h:=u0m x (fun i y=> ah ⟨i,y⟩)
   change s.eval x≠0 at h;rw[rootMultiplicity_eq_zero h,Nat.cast_zero,sub_zero];split_ifs<;>omega
 have ao:(ratModel aux).denom.natDegree<= t.card:=by
  let aj:=(ratModel aux).denom.roots.toFinset;have e:=uxK aux aj Finset.Subset.rfl
  have lo (x:L) (_:x∈aj):(-ord x aux).toNat<=(if x∈t then 1 else 0):=by
   have h:=ap x;split_ifs at h ⊢<;>omega
  have h:=Finset.sum_le_sum lo;rw[e,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h;exact h.trans (Finset.card_le_card (fun x hx=> (Finset.mem_filter.mp hx).2))
 have aC:=uDg5 aux l
 have aE:spatialDegree aux=spatialDegree (rationalOdd (udN D))-2*(data.den.natDegree:ℤ):=by
  have eq:aux=extend jK (planeMap data.auxiliary/planeMap Ndom):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  have am (P:K[X]) (h:P≠0):planeMap P≠0:=fun z=> h
   ((IsFractionRing.injective K[X] E) (by simpa using z))
  rw[eq,uec jK _ (div_ne_zero (am _ data.auxiliary_ne) (am _ Mn)),data.auxiliary_degree]
 have aF:((ratModel aux).num.natDegree:ℤ)=spatialDegree aux+(ratModel aux).denom.natDegree:=by
  unfold spatialDegree RatFunc.intDegree;omega
 have au:t.card=D.n0+D.n1:=by
  unfold t
  rw[Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
   BinaryIRSProfile.card_index,uk0]
  have h:=D.n_sum_eq_N;change D.n0+D.n1+D.n2+D.n3=2097152 at h;omega
 rw[aq] at ar;rw[au] at ao;have mc:q.card=(u4v D n d).card:=Finset.card_map a;rw[mc] at all;have de:=data.derivative_degree;have ph:=data.odd_degree;have pc:=data.plane_excess;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
