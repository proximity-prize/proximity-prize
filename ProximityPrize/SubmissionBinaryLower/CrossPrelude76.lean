import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaReceiptFourTilt76
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaTall52
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
import ProximityPrize.SubmissionBinaryLower.BetaSteep69
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x1
set_option Elab.async false
set_option linter.all false
section ProofsCrossExtra65
namespace ProximityPrize.SubmissionBinaryLower.uAYb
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
set_option maxHeartbeats 4900000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDcA:affineMoments 1048575 2146 14037 2147 = ![2305878,3298942792,0,3459187288650004,5568426737904343939,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDbl:affineMoments 1048575 2146 14037 14037 = ![27827763,209809278242,0,220000734904530134,2072993139328399424474,0,0,0]:=udB_m uDcA (by decide +kernel)
private theorem uDbm:affineMoments 1048575 2146 14037 14038 = ![27829909,209839401644,0,220032321548480699,2073436521049533505379,0,0,0]:=udB_s uDbl (by decide +kernel)
theorem ufc:affineMoments 1048575 2146 14037 16184 = ![30132567,243810130984,1648318994,255653175771834796,2599562794731226682049,26116342948471717081,24906511790988,1769058072210]:=udB_t uDbm (by decide +kernel)
private theorem uBev:affineMoments 1048575 2145 14033 2146 = ![2303731,3294335330,0,3454356021487085,5558058838572719765,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBeU:affineMoments 1048575 2145 14033 14034 = ![27809435,209622730810,0,219805125963435485,2070700515034002009125,0,0,0]:=udB_m uBev (by decide +kernel)
private theorem uBeb:affineMoments 1048575 2145 14033 16178 = ![30109947,243551832042,1646016336,255382329998047725,2596027511489712346365,26072092237996773320,24864310979968,1765763736880]:=udB_t uBeU (by decide +kernel)
theorem ufa:affineMoments 1048575 2145 14033 16179 = ![30109947,243551832042,1646016336,255382329998047725,2596027511489712346365,26072092237996773320,24864310979968,1765763736880]:=udB_s uBeb (by decide +kernel)
private def _cfg : UgZCore.Cfg :=
  ⟨4780, 2146, 912, 1152, 384, 14037, 22621, 24259958671, 401030216, 377007531, 377097663, 5936200000000000000, true, 102823441976, 2,
   ⟨true,1531,11090219126,140,89,427996,15739141983,26827263957,0,0⟩, ⟨true,1531,11090219126,140,89,427996,15739141983,45786051770,0,0⟩,
   30132567, 243810130984, 1648318994, 255653175771834796, 2599562794731226682049, 26116342948471717081, 24906511790988, 1769058072210,
   30109947, 243551832042, 1646016336, 255382329998047725, 2596027511489712346365, 26072092237996773320, 24864310979968, 1765763736880,
   39689684355, 157181055574440, 39674787470, 157106590219000, 39656578075, 157008565943995, 47002277571, 197954705646504, 46944675883, 197632473189632, 58090710267, 264792898353768, 58023977875, 264390344422080, 63526549827, 299601930151848, 63432338750, 299008352273345⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16969089225 2146 16963846350 2145 17942074847 (-1824) 480 (-1056) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3346263079810559393814) 11351433104739027 27456710769384826 13726748863702506 (-12698526890915704) 341168908693952 (-868085438890716) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3346468668305514086470) 11351431990670988 27456863669206988 13726903111019898 (-12697565237126406) 340374672833584 (-868146341495148) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3346679331739205181857) 11351371088066556 27457019070990092 13727058512803002 (-12697606132332486) 340464642286960 (-868024451087938) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6692526150746020353552) 22702866179368107 54913421465940654 27453497690994804 (-25397053748148502) 682337816482432 (-1736170875478774) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6692937327735929738864) 22702863951232029 54913727265584978 27453806185629588 (-25395130440569906) 680749344761696 (-1736292680687638) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6693358654603311929638) 22702742146023165 54914038069151186 27454116989195796 (-25395212230982066) 680929283668448 (-1736048899873218) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)
  (row:294869*1000000<=1000000*t+2418879*n₀+1209322*n₁-1118652*n₃-76475*tau+30003*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYb
end ProofsCrossExtra65
section ProofsBetaClose62
section UnitBetaJoint62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open BetaKernel.NativeTypes ucw ucG ujy
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}
private theorem nLinear : Ndom=linear (algebraMap BF64 Fld) row21:=by
 have t:=tower_eq (φ:=C) 21 le_rfl (Polynomial.X:Fld[X])
 rw[tower_row,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private theorem nCoeff (j:ℕ) (b:j<=20) : Ndom.coeff (2^j)≠0:=by
 rw[nLinear,uek]
 apply (_root_.map_ne_zero (algebraMap BF64 Fld)).mpr
 interval_cases j <;> decide +kernel
private theorem frobSupport (p:Fld[X]) (j n:ℕ) (nd:¬ 2^j∣n) :
 (p^(2^j)).coeff n=0:=by
 rw[<-map_iterateFrobenius_expand 2 p j,coeff_map,coeff_expand (by positivity),if_neg nd,map_zero]
private theorem resPower (j i:ℕ) (h:2^i%(2^(j+3):ℕ)=2^(j+2)) : 2^i=(2:ℕ)^(j+2):=by
 by_cases hi : (j + 3 <= i)
 .have hd:(2:ℕ)^(j+3)∣2^i:=pow_dvd_pow _ hi
  rw[Nat.mod_eq_zero_of_dvd hd] at h
  exact False.elim ((ne_of_gt (by positivity : 0 < (2:ℕ)^(j+2))) h.symm)
 have lt:(2:ℕ)^i<2^(j+3):=Nat.pow_lt_pow_right (by decide) (by omega)
 simpa only [Nat.mod_eq_of_lt lt] using h
theorem source_residue_bound {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) :
  8*data.e.natDegree+4*F.order<=data.source.natDegree:=by
 let j : ℕ := F.j
 let k : ℕ := 2^(j+3)
 let b : ℕ := 2^(j+2)
 let m : ℕ := k*F.e0.natDegree
 have hk:0<k:=by dsimp[k];positivity
 have hb:b<k:=by dsimp[b,k];exact Nat.pow_lt_pow_right (by decide) (by omega)
 have hb0:0<b:=by dsimp[b];positivity
 have total:(b+m)%k=b:=by dsimp[m];rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
 have root:(2^j:ℕ)*8=k:=by dsimp[k];rw[pow_add];rfl
 obtain ⟨N,hN⟩:∃ N,N=Ndom:=⟨_,rfl⟩
 have eq:data.source=N*F.e0^k+F.d0^k:=by
  rw[hN,data.source_form,F.denominator,F.numerator,<-pow_mul,<-pow_mul]
  change _ = Ndom * F.e0 ^ k + F.d0 ^ k
  rw[root]
 have nZ:(F.d0^k).coeff (b+m)=0:=by
  apply frobSupport
  intro dvd
  have z:=Nat.mod_eq_zero_of_dvd dvd
  change (b+m)%k=0 at z
  omega
 have j20:j+2<=20:=by
  dsimp[j]
  have hj:=F.level_bound
  omega
 have nC:N.coeff b≠0:=by
  change N.coeff (2^(j+2))≠0
  rw[hN]
  exact nCoeff (j+2) j20
 have eD:(F.e0^k).natDegree=m:=by rw[natDegree_pow]
 have eC:(F.e0^k).coeff m≠0:=by
  rw[<-eD]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ F.e_nonzero)
 have ns:N.coeff b*(F.e0^k).coeff m≠0:=mul_ne_zero nC eC
 have nzCoeff:(data.source).coeff (b+m)≠0:=by
  rw[eq,coeff_add,nZ,add_zero,coeff_mul]
  rw[Finset.sum_eq_single (b,m)]
  . exact ns
  . intro x hx ne
    by_contra! nz
    have h₁:N.coeff x.1≠0:=fun h=>nz (by simp[h])
    have h₂:(F.e0^k).coeff x.2≠0:=fun h=>nz (by simp[h])
    have dv:k∣x.2:=by
      by_contra nd
      exact h₂ (frobSupport _ _ _ nd)
    have eqx:x.1+x.2=b+m:=Finset.mem_antidiagonal.mp hx
    have modx:x.1%k=b:=by
      have q:=congrArg (fun z:ℕ=>z%k) eqx
      rw[total] at q
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod] using q
    rw[hN,nLinear] at h₁
    obtain ⟨i,hi⟩:=usv _ _ _ h₁
    have ev:x.1=b:=by rw[hi];exact resPower j i (hi ▸ modx)
    have ev₂:x.2=m:=by omega
    exact ne (Prod.ext ev ev₂)
  . simp[Finset.mem_antidiagonal]
 have eK:data.e.natDegree=(2^j)*F.e0.natDegree:=by rw[F.denominator,natDegree_pow]
 have deg:=le_natDegree_of_ne_zero nzCoeff
 rw[eK]
 change 8*(2^j*F.e0.natDegree)+4*2^j<=data.source.natDegree
 have e:b=4*2^j:=by dsimp[b];rw[pow_add];ring
 rw[show 8*(2^j*F.e0.natDegree)=m from by dsimp only [m];rw[<-root];ring,<-e,Nat.add_comm]
 exact deg
theorem uCRS (F:NativeRootLevel data) (five:F.j=5) :
    3*(∑ i:I, sourceOrder data (uh4 i)) <= (data.source.natDegree:ℤ)+4550:=by
 let u:=F.d0.map jK
 let v:=F.e0.map jK
 have un:u≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.d_nonzero
 have vn:v≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr F.e_nonzero
 have cop:IsCoprime u v:=F.reduced.map (Polynomial.mapRingHom jK)
 have sz:u.natDegree=v.natDegree+8192:=by
  have hh:=data.degree_d
  rw[F.numerator,F.denominator,five,natDegree_pow,natDegree_pow] at hh
  unfold u v
  rw[natDegree_map,natDegree_map]
  norm_num at hh
  omega
 obtain ⟨P,b,f,ju,ev,src⟩:=uA8i _ u v (Ndom.map jK) un vn cop sz ujy.uAXS
 have he:P.U=data.source.map jK:=by
  rw[src,data.source_form,F.denominator,F.numerator,five,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,<-pow_mul,<-pow_mul]
  rfl
 let A:Finset I:=Finset.univ.filter fun i=>0<sourceOrder data (uh4 i)
 let R:=A.map uh4
 have joint:Joint P R:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hm:= (Finset.mem_filter.mp hi).2
  unfold sourceOrder at hm
  have hn:data.source.map jK≠0:=by rw[<-he];exact f.un
  have hr: (data.source.map jK).eval (uh4 i)=0:=
   (rootMultiplicity_pos hn).mp (by exact_mod_cast hm)
  have hw:(Ndom.map jK).eval (uh4 i)=0:=by
   change (Ndom.map jK).eval (jK (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,show Ndom.eval _=0 from ujw i,map_zero]
  have z:=hr
  rw[<-he,src,eval_add,eval_mul,hw,zero_mul,zero_add,eval_pow] at z
  have j:u.eval (uh4 i)=0:=by
   by_contra nz
   exact pow_ne_zero _ nz z
  rw[ju,he,ev]
  refine ⟨j,hr,?_⟩
  intro ve
  obtain ⟨a,b,eq⟩:=cop
  have h:=congrArg (Polynomial.eval (uh4 i)) eq
  simp [eval_add,eval_mul,j,ve] at h
 have bd:=umz.uAeU _ f joint
 rw[he,natDegree_map,show R.card=A.card from Finset.card_map _] at bd
 have sub:(∑ i:I,sourceOrder data (uh4 i))<=(A.card:ℤ):=by
  have sep:(data.source.map jK).Separable:=
   (PerfectField.separable_iff_squarefree.mpr data.source_squarefree).map
  calc
   _ <= ∑ i:I,if 0<sourceOrder data (uh4 i) then (1:ℤ) else 0:=by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with ht
    .unfold sourceOrder
     exact_mod_cast rootMultiplicity_le_one_of_separable sep (uh4 i)
    exact le_of_not_gt ht
   _ = _:=by rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaJoint62
section UnitBetaResult60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem pay1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3<=l/\l<=4) (infty:3*A+8*R+S-8*U<=3*W-8):
 Rate.paid ulU 3997610 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.J60
open udk
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
end Jet60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2<=F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁<=4 \/ D₁.j<=1 then D₁.fee x else 0
theorem ofSite {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with hh
 .exact B
 have h : ¬level F D₁<=4 := fun u => hh (Or.inl u)
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁<=4):2<=F.j/\level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (uh4 i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show uh4 i=jK (BinaryIRSProfile.domain i) from rfl,
  <-eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁<=4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈uoo data,amount F D₁ x)<=0:=by
 by_cases h:level F D₁<=4 \/ D₁.j<=1
 .simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆uoo data):
    f.rootMultiplicity x=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(uAVT data x).mpr hp
    simp only[uoo,Finset.mem_union];tauto)
   have nn:0<=tauOrder data x:=Int.natCast_nonneg _
   omega
  rcases h with h|h
  .have f:=grid F D₁ c qn x h
   rw[empty] at f
   unfold zz tt po leadingOrder sourceOrder ROrder ord at f
   rw[miss,miss,miss,miss,miss] at f
   .simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
    exact f.miss
   all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
  have f:=uAuC c qn D₁ x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  .simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   rcases (by omega:D₁.j=0\/D₁.j=1) with e|e
   .simpa using f.first e
   .simpa using f.second e
  all_goals intro y hy;clear * - hy;simp only[uoo,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i<=3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1/\2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) \/
   (D.k i=2/\1<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) ->
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) ->
    (if F.j<=2 then 16 else 32)<= q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J
 hit₄:∀ i,D.k i=1->2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)->
    2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)->
    (if F.j<=2 then 16 else 32)<= q.rootMultiplicity (BinaryIRSProfile.domain i)->
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (uh4 i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3,_⟩:=
  uAVe data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1/\0<nodeROrder data i:=
  uCaW data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=uCTf row (M.cap i) pos hH3 hpole3
 have one:=data.uCRh i liftY G.middle row
 have enter (ha:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1<=ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4<=(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j<=2 then 16 else 32)<=q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  .clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(uCNu F sm).trans (F.u45 (uh4 i))
  rw[uAGs] at div
  unfold nodeTau at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (uh4 i)):
   po Ndom (uh4 i)=sourceOrder data (uh4 i):=by
  rw[po_node,uA96,(uAh6 i).2,Nat.cast_one]
  rw[uAGs] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (uh4 i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (uh4 i)
 unfold sample
 apply ofSite
 simp only[uAVl,uAi3,uAGs,uA96,po_node] at R fl ⊢
 rw[uAi2 D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 .intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (uAVV i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 .intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (uAVV i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 .intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (uAVV i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 .intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear * - ha;omega) (uAVV i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0->ROrder data x<0 ->
   BetaExteriorPoleClass (leadingOrder D x) (u2P D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=uCTd row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[uAeI D G.middle x out]
 exact makeOutside row hpole' (uCZT G x liftY row) hD ho (fun i j k=>(he i j k).1) (uCCC G x liftY row) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:ubN) (cap:∀ i,D.k i<=3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3<=D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3<=D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold ubN.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold ubN.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3<= D.k i).card=D.n3:=by
  unfold ubN.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:ubN) (w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (uh4 i)))=
  w.e*(ujU D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (uh4 i))=
   if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[uAVl]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.ucc
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1<=((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear * - mult;omega
  simp only[cond]
 simp only[pt,<-Finset.sum_filter,ujU,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,<-Finset.sum_filter]
theorem aggregate (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uAtE F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.u45 x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem data68 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (m:0<tauOrder data x -> po Ndom x=sourceOrder data x) :
 EarlyInfo68 D₁.j (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
   (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) := by
 have eq (e:D₁.j<=1) : amount F D₁ x=D₁.fee x := by
  exact if_pos (Or.inr e)
 have f:=uAuC c qn D₁ x
 refine ⟨⟨?_,f.firstEven,?_,f.secondEven⟩,?_,?_⟩
 . intro h; rw[eq (by omega)]; exact f.first h
 . intro h; rw[eq (by omega)]; exact f.second h
 . intro level ht
   have hp:0<tauOrder data x:=by omega
   exact (ready c qn x hp (m hp)).jet74 D₁ level ht
 intro hr
 have r:=ready c qn x hr.1 (m hr.1)
 have b:=r.uB7r D₁ (Int.natCast_nonneg _) hr
 refine ⟨b.parity,?_,?_,b.shifted⟩
 . intro h; rw[eq (by omega)]; exact b.first h
 . intro h; rw[eq (by omega)]; exact b.second h
private theorem liftDerivative76 {x:L} {A V e:FractionRing L[X]} {a m:ℤ}
  (ha:Ge x A a) (hV:Ge x (V+e) (-m)) (he:Ge x e 0):
  Ge x (rationalDerivative (A*V)) (min a (a-m)-1):=by
 have p:Ge x (A*(V+e)) (min a (a-m)):=
  (ha.prod hV).weak (by omega)
 have q:Ge x (A*e) (min a (a-m)):=
  (ha.prod he).weak (by omega)
 have z:=p.add q
 have eq:A*(V+e)+A*e=A*V:=by
  rw[mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[eq] at z
 exact z.diff (Or.inl le_rfl)
private theorem slope_of_pole {x:L} {V:FractionRing L[X]} {k:ℕ} {a H ρ τ y m:ℤ}
  (budget:0<=m→m<=2*(a+2*ρ)+2-(if k=4 then 0 else ufX k))
  (h:Ge x (rationalDerivative V) (min a (a-m)-1)) (g:u9T x V a H ρ τ y):
  SlopeGuard k a H ρ τ y:=by
 intro ht ha hb hc
 have hl:min a (-a-4*ρ-2+(if k=4 then 0 else ufX k))-1<=min a (a-m)-1:=by
  by_cases hm:0<=m
  .have p:=budget hm
   omega
  .omega
 exact g ht ha hb hc _ (h.weak hl)
theorem slopeAtNode (G:PlaceInputs D p q r) (cap:∀ i,D.k i<=3) (i:I):
  SlopeGuard (D.k i) (leadingOrder D (uh4 i)) (middleOrder D (uh4 i))
    (ROrder data (uh4 i)) (tauOrder data (uh4 i)) (sourceOrder data (uh4 i)):=by
 obtain ⟨liftY,_,_,vn,row,_,_,_⟩:=uAVe data i ((cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 let x:=BinaryIRSProfile.domain i
 let m:ℤ:= -ord x (planeValue S+planeMap liftY)
 have ha:Ge (uh4 i) (pol (D.gj 2)) (nodeLeading D i):=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  unfold nodeLeading
  rw[show uh4 i=jK x from rfl,<-eq_rootMultiplicity_map (jK).injective]
 have ve:Ge (uh4 i) (extend jK (planeValue S)+pol liftY) (-m):=by
  right
  rw[pol,<-map_add,show uh4 i=jK x from rfl,ord_extend jK x _ vn]
  dsimp[m]
  omega
 have hu:Ge (uh4 i) (pol liftY) 0:=by
  right
  rw[pol,extend_algebraMap,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=node64 G i liftY row
 rw[uAVl,uAi2 D G.middle,uAi3,uAGs,uA96]
 apply slope_of_pole (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole hn
 rw[row.determinant_order] at hw
 simpa only[m,x,nodeLeading,nodeROrder,if_neg (show D.k i≠4 by have:=cap i;omega)] using hw
theorem slopeOutside (G:PlaceInputs D p q r) (x:L) (out:Outside x):
  SlopeGuard 4 (leadingOrder D x) (middleOrder D x) (ROrder data x)
    (tauOrder data x) (sourceOrder data x):=by
 obtain ⟨liftY,_,row,_⟩:=uA9e data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 let e:FractionRing L[X]:=algebraMap L[X] (FractionRing L[X]) liftY
 let m:ℤ:= -ord x (extend jK (planeValue S)+e)
 have ha:Ge x (pol (D.gj 2)) (leadingOrder D x):=(po_at x _ D.ucc).ge
 have ve:Ge x (extend jK (planeValue S)+e) (-m):=Or.inr (by dsimp[m];omega)
 have hu:Ge x e 0:=by
  right
  rw[show e = algebraMap L[X] (FractionRing L[X]) liftY from rfl,ord_algebraMap]
  positivity
 have d:=liftDerivative76 ha ve hu
 have g:=uCCC G x liftY row
 rw[uAeI D G.middle x out]
 apply slope_of_pole (k:=4) (m:=m) (V:=zv S) ?_ d g
 intro hn
 have hw:=row.plane_pole
 rw[row.determinant_order] at hw
 rw[if_pos (show (4:ℕ)=4 by rfl),sub_zero]
 change m<=2*(leadingOrder D x+2*ROrder data x)+2
 have hwb:m<=2*(leadingOrder D x+2*ROrder data x):=by
  simpa only[m,e,leadingOrder,ROrder] using hw
 omega
def uBRA (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m -> h∣τ ->
 Pole72 a H ρ τ -> EarlyInfo68 j a ρ τ y t φ -> SlopeGuard k a H ρ τ y ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ h τ) φ+r.node k+(r.i*i+r.m*m)
def uBSl (h A:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B /\ 8*U+4*h<=S /\
  ∀ (p:Mix) (r:Rate),uBRA p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem uBTL (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 uBSl F.order (D.gj 2).natDegree (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,by exact_mod_cast source_residue_bound F,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (ucQ F.order (tauOrder data x)) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map uh4
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
   cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.u45 _) (by
   obtain ⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
     G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
   rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
   exact h) (data68 F D₁ c G.qNonzero _ (by
    intro ht
    have site:=atNode F D₁ c G M i
    unfold sample at site
    have hy:=site.node (M.cap i)
    rw[po_node,(uAh6 i).2,Nat.cast_one]
    exact (hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
   G.pSquare G.qSquare G.rSquare x hout
  have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
   rw[uAeI D G.middle x hout]
   exact raw72
  have site:=outside F D₁ c G x hout
  have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
   intro ht
   rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
   unfold sample at site
   exact ((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[<-Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" => BinaryIRSProfile.Field
theorem exceptionalLeadExact76 {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r)
  (p0:S.P0=0) (m21:S.M21≠0):
  2*((ujU D).card:ℤ)<=((D.gj 2).natDegree:ℤ)+(denominator (D.gj 2)).natDegree:=by
 let w : J60.Rate := ⟨0,0,0,0,0,2,0⟩
 have nodes:(Finset.univ:Finset I).map uh4 ⊆ uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hn (i:I):
   w.pen (D.k i) (leadingOrder D (uh4 i))<=
     leadingOrder D (uh4 i) + leadingOrder D (uh4 i)%2:=by
  have ha:0<=leadingOrder D (uh4 i):=Int.natCast_nonneg _
  unfold J60.Rate.pen
  dsimp [w]
  split_ifs <;> omega
 have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>hn i)
 have hb:=Finset.sum_le_sum_of_subset_of_nonneg nodes
   (fun x _ _ => show 0<= leadingOrder D x+leadingOrder D x%2 from by
    have ha:0<=leadingOrder D x:=Int.natCast_nonneg _
    omega)
 rw[Finset.sum_map] at hb
 have hs:=hsum.trans hb
 rw[J60.sum_pen,Finset.sum_add_distrib] at hs
 obtain ⟨ha,_,_,_,ho⟩:=uASD data
 rw[ha,ho] at hs
 change 2*((ujU D).card:ℤ)<=_ at hs
 exact hs
theorem gapCap76 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i<=3) (many:ueX.A6430<=Az.card):
  G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
    2*count f.k 3-235680:=by
 have split (i:I):
    2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
      (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i <;> decide
 have forced:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=> f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have third:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d cap
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  third,show (three f).card=count f.k 3 from rfl]
 have manyZ:(1476660:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,h1]
open ubQ.Jet60
private theorem smallGeoSite {k l:ℕ} {a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2/\1<=a then (1:ℤ) else 0)<=
     8*a+20*r-8*τ+y+(if k=0 then 12 else 0)+(if k=1 then 7 else 0)-(if k=3 then 16 else 0):=by
 have cap:=s.kind
 interval_cases k
 .have y0:=s.node (by decide)
  simp only [show ¬(0:ℕ)=2 by decide,false_and,if_false,if_true,show ¬(0:ℕ)=1 by decide,
    show ¬(0:ℕ)=3 by decide,add_zero,sub_zero]
  have h:= (s.z rfl).1
  split_ifs at y0 <;> omega
 .have hy:=s.node (by decide)
  obtain ⟨hd,_,h,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  .have ty:0<τ:=(h eq).1
   rw[if_pos ty] at hy
   omega
  .split_ifs at hy <;> omega
 .have hy:=s.node (by decide)
  obtain ⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1<=a
  .rw[if_pos ha]
   rcases h with ⟨hz,he⟩ | ⟨hp,he⟩
   .rw[if_neg (by omega)] at hy
    omega
   .rw[if_pos hp] at hy
    omega
  .rw[if_neg ha]
   split_ifs at hy <;> omega
 .have hy:=s.node (by decide)
  have hd:=(s.tri rfl).1
  norm_num
  split_ifs at hy <;> omega
 .have h:=s.out rfl
  norm_num
  omega
private theorem wideGeoSite {k l:ℕ} {a H r τ y t p i m:ℤ}
  (s:Site k l a H r τ y t p i m):
  (if k=2/\1<=a then (2:ℤ) else 0)<=
     2*(8*a+20*r-8*τ)+2*y+H-a+(if k=0 then 26 else 0)+(if k=1 then 16 else 0)-
       (if k=3 then 31 else 0):=by
 have cap:=s.kind
 interval_cases k
 .have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain ⟨hd,h⟩:=s.z rfl
  norm_num
  rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
  .rw[if_neg (by omega)] at hy
   omega
  .rw[if_pos hp] at hy
   omega
  .rw[if_pos hp] at hy
   omega
 .have hy:=s.node (by decide)
  have mid:=s.low (by decide)
  obtain ⟨hd,h,zero,_,_⟩:=s.o rfl
  norm_num
  by_cases eq:8*a+20*r-8*τ= -8
  .obtain ⟨hp,hh⟩:=zero eq
   rw[if_pos hp] at hy
   omega
  .have above:-4<=8*a+20*r-8*τ:=by omega
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   .rw[if_neg (by omega)] at hy
    omega
   .rw[if_pos hp] at hy
    omega
   .rw[if_pos hp] at hy
    omega
 .have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain ⟨hd,h,_,_,_,_⟩:=s.d rfl
  norm_num
  by_cases ha:1<=a
  .rw[if_pos ha]
   rcases h with ⟨hz,hs⟩ | ⟨hp,hs|hs⟩
   .rw[if_neg (by omega)] at hy
    omega
   .rw[if_pos hp] at hy
    omega
   .rw[if_pos hp] at hy
    omega
  .rw[if_neg ha]
   split_ifs at hy <;> omega
 .have hy:=s.node (by decide)
  have mid:=s.mid (by decide)
  obtain ⟨hd,ha,_⟩:=s.tri rfl
  norm_num
  split_ifs at hy <;> omega
 .have mid:=s.mid (by decide)
  obtain ⟨⟨yl,yh⟩,_,hd,_,hs,_,_,_,_⟩:=s.out rfl
  norm_num
  rcases hs with hs|hs
  .by_cases zero:8*a+20*r-8*τ=0
   .by_cases hp:0<τ
    .have hy:=(s.out rfl).2.1 hp
     omega
    .have ht:=s.ht
     omega
   .omega
  .omega
def Geo76 (W n0 n1 v den E:ℤ):Prop:=
  2097176+E+16*v<=8*W+12*n0+7*n1 /\
  4194354+4*E+31*v<=17*W+26*n0+16*n1+den
theorem invoiceGeo76 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l j:ℕ}
  (bounds:Bounds W A R H Y₀ S U C B) (sites:2*E<= A+den)
  (invoice:∀ (p:Mix) (r:Rate),uBRA p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  Geo76 W n0 n1 v den E:=by
 have h₀:=invoice ⟨1,0,0,1,0,0,0⟩ ⟨12,7,16,0,0,1,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=smallGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 have h₁:=invoice ⟨2,1,-1,2,0,0,0⟩ ⟨26,16,31,0,0,2,0⟩ (by
  intro k a H r τ y t φ i m s _ _ _ _
  have hs:=wideGeoSite s
  simp [Rate.pen,Rate.node,Mix.eval]
  linarith only[hs])
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=bounds
 simp [Rate.total,Mix.eval] at h₀ h₁
 exact ⟨by linarith only[h₀,hu,hy],by linarith only[h₁,hu,hy,hm,sites]⟩
theorem numeratorCapTight76 {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (G:PlaceInputs D p q r)
  (cap:∀ i,D.k i<=3):
  4*(data.e.natDegree:ℤ)<=betaWeight D+D.n0+D.n1:=by
 let w:Rate:=⟨1,1,0,0,0,0,0⟩
 let nodes:Finset L:=(Finset.univ:Finset BinaryIRSProfile.Index).map uh4
 let ext:=uoo data \ nodes
 have sub:nodes⊆uoo data:=by
  intro x hx
  simp only[uoo,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have union:nodes∪ext=uoo data:=Finset.union_sdiff_of_subset sub
 have disj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have row (x:L):=
  uCZl data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    (fun i=> (cap i).trans (by decide)) x
 have node (i:BinaryIRSProfile.Index):
    4*tauOrder data (uh4 i)<=((q.map jK).rootMultiplicity (uh4 i):ℤ)+w.node (D.k i):=by
  rcases row (uh4 i) with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  .have ij:j=i:=uh4.injective e
   subst j
   have hw:=a.wronskian_order
   have hH:=a.middle_lower
   have ha:=a.leading_nonnegative
   have hy:=a.source_order
   have hk:=cap i
   have hz (h:2<=D.k i):=a.middle_high h
   change 4*((data.d.map jK).rootMultiplicity (uh4 i):ℤ)<=_
   interval_cases hk' : D.k i <;>
    simp [w,Rate.node,hk'] <;> (try have hhh:=hz (by omega)) <;>
    split_ifs at hy <;> omega
  .exact (out i rfl).elim
 have off (x:L) (hx:x∈ext):
    4*tauOrder data x<=((q.map jK).rootMultiplicity x:ℤ):=by
  rcases row x with ⟨j,e,m,_,a,_⟩ | ⟨out,m,a,_⟩
  .exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩)).elim
  .have ha:=a.leading_nonnegative
   have hH:=a.middle_nonnegative
   have ht:=a.numerator_nonnegative
   have hwr:=a.wronskian_order
   have hy:=a.source_unit_at_denominator_root
   change 4*((data.d.map jK).rootMultiplicity x:ℤ)<=_
   by_cases hp:(0:ℤ)<((data.d.map jK).rootMultiplicity x:ℤ)
   .have hy:=hy hp
    linarith only[ha,hH,hwr,hy]
   .have hq:0<=((q.map jK).rootMultiplicity x:ℤ):=Int.natCast_nonneg _
    omega
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset BinaryIRSProfile.Index)) (fun i _=>node i)
 have he:=Finset.sum_le_sum (s:=ext) (fun x hx=>off x hx)
 rw[Finset.sum_add_distrib,sum_node D cap] at hn
 dsimp [w] at hn
 have full:=add_le_add hn he
 rw[<-Finset.sum_map (f:=fun x=>4*tauOrder data x) (e:=uh4),
  <-Finset.sum_map (f:=fun x=>((q.map jK).rootMultiplicity x:ℤ)) (e:=uh4)] at full
 change (∑ x∈nodes,4*tauOrder data x)+(∑ x∈ext,4*tauOrder data x)<=
  ((∑ x∈nodes,(((q.map jK).rootMultiplicity x):ℤ))+(1*(D.n0:ℤ)+1*(D.n1:ℤ)-0*(D.n3:ℤ)))+
    ∑ x∈ext,(((q.map jK).rootMultiplicity x):ℤ) at full
 rw[add_right_comm,<-Finset.sum_union disj,<-Finset.sum_union disj,union,<-Finset.mul_sum,(uASD data).2.2.1] at full
 have hq:=natDegree_derivative_le (D.gj 2*D.gj 1)
 rw[<-G.qSquare,natDegree_pow] at hq
 have deg2:=D.uh3 2
 have deg1:=D.uh3 1
 have wf:=D.hWF_lo
 norm_num [wY] at deg1 deg2 wf
 have qcap:(q.natDegree:ℤ)<=1048576+betaWeight D:=by
  unfold betaWeight
  have hq':=(hq.trans (Nat.sub_le _ _)).trans natDegree_mul_le
  omega
 have mulsum:=uj9 (q.map jK) (uoo data)
 rw[natDegree_map_eq_of_injective (jK).injective] at mulsum
 have deg:(∑ x∈uoo data,(((q.map jK).rootMultiplicity x):ℤ))<=q.natDegree:=by exact_mod_cast mulsum
 linarith only[full,qcap,deg]
theorem boostedFourEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1) (sc:S<=2097152+8*U)
 (paid:(⟨6251243,2944490,3936928,1003588,136791,283376,304671⟩:Rate).total
  ((⟨288026,1732940,-37148,-31736,-1695782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6251243,2944490,3936928,1003588,136791,283376,304671⟩
   3999926 10584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem boostedFourExceptionalEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1) (sc:S<=2097152+8*U)
 (paid:(⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩:Rate).total
  ((⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩
   3999926 584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem boostedFourDenEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1) (sc:S<=2097152+8*U)
 (paid:(⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩:Rate).total
  ((⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩
   3999926 584 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc,sc]
theorem uBYhEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-191351,-1477322,2766709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYgEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩:Rate).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYiEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYhBoostEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨315536,1475712,0,-193351,-1493322,2782709,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4017610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYXEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩:Rate).total
  ((⟨319600,1443200,0,138872,-1444824,1445824,413600⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def NativeTest76 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m -> h∣τ ->
 Pole72 a H ρ τ -> EarlyInfo68 j a ρ τ y t φ -> SlopeGuard k a H ρ τ y ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def NativeCharge76 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B /\ 4*U<=W+n0+n1 /\ S<=2097152+8*U /\
  ∀ (p:Mix) (r:Rate),NativeTest76 p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
theorem nativeCharge76 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 NativeCharge76 F.order (level F D₁) D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=uASD data
 let s:=uoo data
 have he:8*(data.e.natDegree:ℤ)<=(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,ucQ76 F.order (tauOrder data x),∑ x∈s,amount F D₁ x,
  ⟨uAiR data G M.cap,(uAZ3 data G p0 m21).1,hsy,he,uBlE76 F s,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,uAZ0 data G⟩,numeratorCapTight76 (data:=data) G M.cap,?_,?_⟩
 .have hs:=natDegree_add_le (Ndom*data.e^8) (data.d^8)
  rw[<-data.source_form,natDegree_mul (show Ndom≠0 from fun eq=>by
   have hh:=udu
   rw[eq,natDegree_zero] at hh
   omega) (pow_ne_zero _ data.e_ne),natDegree_pow,natDegree_pow,udu,data.degree_d] at hs
  omega
 .intro b w test
  let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
    (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
    (ucQ76 F.order (tauOrder data x)) (amount F D₁ x)
  let nodes:Finset L:=(Finset.univ:Finset I).map uh4
  let ext:Finset L:=s \ nodes
  have hnodes_sub:nodes ⊆ s:=by
   intro x hx
   simp only[s,uoo,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
  have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
  have hnode (i:I):
    w.den*(leadingOrder D (uh4 i)%2)+w.pen (D.k i) (leadingOrder D (uh4 i))<=
    cost (uh4 i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
   test (atNode F D₁ c G M i) (F.u45 _) (by
    obtain ⟨_,_,_,_,_,_,_,h⟩:=uAVe data i ((M.cap i).trans (by decide))
      G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    rw[uAVl,uAi3,uAGs,uAi2 D G.middle]
    exact h) (data68 F D₁ c G.qNonzero _ (by
     intro ht
     have site:=atNode F D₁ c G M i
     unfold sample at site
     have hy:=site.node (M.cap i)
     rw[po_node,(uAh6 i).2,Nat.cast_one]
     exact (hy.trans (if_pos ht)).symm)) (slopeAtNode G M.cap i)
  have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)<=cost x:=by
   have hout:Outside x:=fun i hi=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
   obtain ⟨_,_,_,_,raw72⟩:=uAim data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x hout
   have pole:Pole72 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x):=by
    rw[uAeI D G.middle x hout]
    exact raw72
   have site:=outside F D₁ c G x hout
   have h:=test site (F.u45 x) pole (data68 F D₁ c G.qNonzero x (by
    intro ht
    rw[po,Polynomial.rootMultiplicity_eq_zero (u0m x hout),Nat.cast_zero]
    unfold sample at site
    exact ((site.out rfl).2.1 ht).symm)) (slopeOutside G x hout)
   simpa [Rate.pen,Rate.node,cost] using h
  have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
  have hx:=Finset.sum_le_sum (s:=ext) hext
  have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
   rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum_mark,sum_mark]
  have all:
     (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(ujU D).card<=
     (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
   rw[<-hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    hp,sum_pen,sum_node D M.cap] at hn
   linarith only[hn,hx]
  unfold s at all
  rw[<-Finset.mul_sum,hso] at all
  simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum] at all
  rw[hsa,hsr,hsτ] at all
  exact all
structure FourRates76 (W n0 n1 v den E i m:ℤ):Prop where
 exceptional : boostedPaid76 ulU4Exceptional76 3999926 584 W n0 n1 v den E i m
 tilted : boostedPaid76 ulU4Geo76 3999926 10584 W n0 n1 v den E i m
 denominatorRate : boostedPaid76 ulU4Den76 3999926 584 W n0 n1 v den E i m
 bpfour0 : boostedPaid76 bpRfour0 3999992 0 W n0 n1 v den E i m
 bpfour1 : boostedPaid76 bpRfour1 3999995 0 W n0 n1 v den E i m
 bpfour2 : boostedPaid76 bpRfour2 3999993 0 W n0 n1 v den E i m
 bpfour3 : boostedPaid76 bpRfour3 3999990 0 W n0 n1 v den E i m
theorem fourRates76 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0)
 (h:(F.order:ℤ)=4) (jl:3<=level F D₁ /\ level F D₁<=4):
 FourRates76 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (ujU D).card J.card J₄.card:=by
 obtain ⟨A,R,H,Y₀,S₀,U,C,B,bnd,uc,sc,invoice⟩:=nativeCharge76 F D₁ c G M p0 m21
 refine ⟨boostedFourExceptionalEnvelope76 bnd uc sc ?_,
   boostedFourEnvelope76 bnd uc sc ?_,boostedFourDenEnvelope76 bnd uc sc ?_,
   bpEfour0 bnd uc sc ?_,
   bpEfour1 bnd uc sc ?_,
   bpEfour2 bnd uc sc ?_,
   bpEfour3 bnd uc sc ?_⟩
 .exact invoice _ _ (fun s dv _ _ _=>cert076 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>cert76 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>certDen76 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>bpCfour0 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>bpCfour1 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>bpCfour2 h jl s dv)
 .exact invoice _ _ (fun s dv _ _ _=>bpCfour3 h jl s dv)
end
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
end ProofsBetaClose62
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def f4Rdeep1 : Rate:=⟨5059036,2103729,39369,190682,10790,1383987,42687⟩
theorem f4Ldeep1k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ+5059036:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f23,⟨f27,f27_1⟩,⟨f29,f29_1⟩,f36,f37,f97,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,_,_,⟨g1,g1_1⟩,⟨g5,_⟩,_,_,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-5059037:=by clear * - bad0;omega
 rcases f23 with f23|f23|f23<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>linarith);linarith]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)]);linarith;linarith])])])]);(cases bpT x3 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)]);linarith;linarith])])])])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)]);linarith;linarith])])])]);(cases bpT t 1<;>[(cases bpT x4 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith])]);linarith;linarith])])])])])]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x1 2<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>linarith)]);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x8 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);linarith;linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x1 2<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x6 2<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x8 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);linarith;linarith])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x1 2<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bpT x3 3<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bpT x8 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);linarith;linarith]);(cases bpT x3 (-1)<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x4 (-2)<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT x6 1<;>linarith)])])]);linarith])])]);(cases bpT x4 0<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x1 2<;>linarith);(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])]);(cases bpT x3 3<;>linarith);(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])]);(cases bpT x8 2<;>[linarith;(cases bpT x4 1<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith])])]);linarith;(cases bpT x2 0<;>[(cases bpT x6 2<;>linarith);linarith]);linarith;linarith])])])])])]
theorem f4Sdeep1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+5059036:=by
 have hL:=f4Ldeep1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem f4Ldeep1k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ+2103729:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,f42,f43,f97,⟨f111,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-2103730:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x5 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])]);linarith])]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])])]);linarith;linarith])])]);(cases bpT x1 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x6 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x6 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x6 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>linarith)])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);linarith;linarith])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)]);linarith])]);(cases bpT x2 2<;>linarith)])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);linarith;linarith])])]);(cases bpT x6 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x6 (-2)<;>[(rcases f18 with f18|f18|f18<;>[linarith;(cases bpT x2 5<;>linarith);linarith]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT ρ 2<;>linarith)])])])])])]);linarith])])]);(cases bpT x1 1<;>[(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])]);(cases bpT x6 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT x1 3<;>[(cases bpT τ 2<;>linarith);linarith]);(cases bpT t 3<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])]);linarith;linarith])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])]);linarith;linarith])])])])]);(cases bpT x2 1<;>[linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>linarith)])])]);linarith;linarith])])])]);(cases bpT t 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])]);linarith;linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x3 2<;>linarith)])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith)])])]
theorem f4Sdeep1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+2103729:=by
 have hL:=f4Ldeep1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem f4Ldeep1k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0-1383987*xA+3223410*xC-305855*y+4082680*ρ-3999994*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,⟨f110,f110_1⟩,_,f112,⟨f113,f113_1⟩,_,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0+1383987*xA-3223410*xC+305855*y-4082680*ρ+3999994*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x2 2<;>linarith);(cases bpT x1 4<;>linarith)])])])])])])])]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x2 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x3 1<;>linarith);(cases bpT x3 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 3<;>linarith);linarith])]);linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>linarith)]);(cases bpT x1 1<;>[(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])]);(cases bpT ρ 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 1<;>linarith)]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])])]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>[(cases bpT x4 1<;>[(cases bpT x1 1<;>linarith);linarith]);linarith]);(cases bpT x3 3<;>linarith);linarith]);linarith;linarith;linarith])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x2 2<;>linarith);(cases bpT x1 4<;>linarith)])])])])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 1<;>[linarith;(cases bpT x4 1<;>linarith)])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x4 2<;>linarith)]);(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])])])]);linarith])])]
theorem f4Sdeep1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))-1383987*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=f4Ldeep1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem f4Ldeep1k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ-39369:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ+39368:=by clear * - bad0;omega
 cases bpT x2 1<;>linarith
theorem f4Sdeep1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))-39369:=by
 have hL:=f4Ldeep1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem f4Ldeep1k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,f44,f45,f97,_,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g4,g4_1⟩,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;(cases bpT x6 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])]);(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)]);linarith])])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])]);(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])]);(cases bpT x6 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;(cases bpT x7 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith]);(cases bpT a 1<;>linarith);linarith])])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])]);(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT a 2<;>[(cases bpT t 1<;>[(cases bpT x7 0<;>linarith);(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x5 1<;>linarith);(cases bpT x1 1<;>linarith);linarith])]);(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])])]);(cases bpT x2 3<;>[(rcases f20 with f20|f20<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])]);(cases bpT x7 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);(rcases f20 with f20|f20<;>[linarith;(cases bpT t 1<;>linarith)])])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x7 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT x4 2<;>[linarith;(cases bpT x5 2<;>linarith)]);linarith])]);(cases bpT t 1<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT x5 1<;>linarith);linarith])]
theorem f4Sdeep1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+0:=by
 have hL:=f4Ldeep1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem f4Cdeep1 {j:ℕ} (lev:2<=j) :
 uAC676 ⟨204134,2392831,-25903,-305855,-2366922,3223410,0⟩ f4Rdeep1 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=f4Sdeep1k0 s div info lev
  norm_num [f4Rdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep1k1 s div info lev
  norm_num [f4Rdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep1k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [f4Rdeep1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=f4Sdeep1k3 s div info lev
  norm_num [f4Rdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep1k4 s div info lev
  norm_num [f4Rdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem f4Edeep1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:f4Rdeep1.total
  ((⟨204134,2392831,-25903,-305855,-2366922,3223410,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 f4Rdeep1
   3999991 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[f4Rdeep1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
