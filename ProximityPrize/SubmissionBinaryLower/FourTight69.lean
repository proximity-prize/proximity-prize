import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false

section ProofsPureBudget65
section UnitCrossExtra66
namespace ProximityPrize.SubmissionBinaryLower.uAC2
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
private theorem uDcP:affineMoments 1048575 2750 15221 2751 = ![3785376,6939856000,0,7276956035272000,15010541061757318000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2750 15221 15221 = ![38084111,315131142460,0,330438587082879000,3384825916090918217875,0,0,0]:=by
 apply udB 1048575 2750 15221 2751 6235 0 2750 0 2751 0 0 (by decide) _ _ uDcP
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2750 15221 15222 = ![38086861,315173000210,0,330482478069305375,3385493980795314071750,0,0,0]:=by
 rw[show (15222:ℕ)=15221+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2750 15221 17972 = ![41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000]:=by
 apply udB 1048575 2750 15221 15222 1375 1 2750 2 2748 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfB:affineMoments 1048575 2749 15217 2750 = ![3782625,6932290750,0,7269023307035875,14988726059107974250,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2749 15217 15218 = ![38063391,314893555228,0,330189459096710491,3381597436538612702278,0,0,0]:=by
 apply udB 1048575 2749 15217 2750 6234 0 2749 0 2750 0 0 (by decide) _ _ uBfB
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2749 15217 17966 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 apply udB 1048575 2749 15217 15218 1374 1 2748 2 2748 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2749 15217 17967 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 rw[show (17967:ℕ)=17966+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,731,11111695146,162,170,427915,7508886787,(if q=1 then 18618484781 else 33483628391),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5133 26221 28126555723 227053827 q (674236113*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5F:rankKerD 5133 2750=56533368161∧localMoment 5133 2750=250390656904918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5E:rankKerD 5133 2749=56517351214∧localMoment 5133 2749=250297018635332:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5G:rankKerD 5134 2750=56557827670∧localMoment 5134 2750=250535627561365:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5D:rankKerD 5132 2749=56492904722∧localMoment 5132 2749=250152157140013:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6p:rankKerD 6533 2750=96163810061∧localMoment 6533 2750=513685424090718:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6o:rankKerD 6530 2749=96038890535∧localMoment 6530 2749=512792276262385:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC2
namespace ProximityPrize.SubmissionBinaryLower.uAC2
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
private def _cfg : UgZCore.Cfg :=
  ⟨5133,2750,1265,1400,1,15221,26221,28142523513,229379959,782338914,782454414,5936200000000000000,true,187046639340,3,⟨true,738,10006211243,180,171,427914,7585662812,17589776903,0,0⟩,⟨true,738,10006211243,180,171,427914,7585662812,31387824654,0,0⟩,41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000,41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250,56533368161,250390656904918,56517351214,250297018635332,56492904722,250152157140013,56557827670,250535627561365,56492904722,250152157140013,91872586526,482639644933173,91782660394,482011502684045,96163810061,513685424090718,96038890535,512792276262385⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA5F, uA5E, uA5D, uA5G, uA5D, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uA6p, uA6o⟩
private theorem _aw : _cfg.checkAW 18843941325 2750 18838698450 2749 20465186119 (-2530) 270 (-2528) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9467472500001797965850) 32734163542034332 76492628928284896 38242034842068094 (-36467791243349990) 3489557290684 (-2958157999901500) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9468100006739108521630) 32734161993884365 76492979574847706 38242387297671312 (-36466030370789334) 3841450561908 (-2958286177327250) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9468595709839882285755) 32734033816458615 76493333537660206 38242741260483812 (-36466068145476834) 4195133561908 (-2958029682569500) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18934944987902602463656) 65468327042226773 152985257758794822 76484069635254202 (-72935582440085792) 6979114576964 (-5916315996021750) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18936200001377223575216) 65468323945926839 152985959051920442 76484774546460638 (-72932060694964480) 7682901119412 (-5916572350873250) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18937191407578771103466) 65468067591075339 152986666977545442 76485482472085638 (-72932136244339480) 8390267119412 (-5916059361357750) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:289263*1000000≤1000000*t+2336795*n₀+1168273*n₁-1114047*n₃-90374*tau+119*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.uAC2
end UnitCrossExtra66

section UnitPureBudget65
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uAog
open Polynomial ubl ubY uu7
open ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "ι" => planeMap
local notation "δ" => rationalDerivative
local notation "d" => spatialDegree
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p:K[X]) (pn:p≠0):ι p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem plus {a b:E} (bn:b≠0) (h:d a<d b):
  a+b≠0 ∧ d (a+b)=d b:=by
 by_cases az:a=0
 ·simpa only[az,zero_add] using And.intro bn (rfl:d b=d b)
 exact usV az bn h

private theorem smallPlus (a b:E) (l:ℤ) (az:0≤l) (ha:d a≤l) (hb:d b≤l):d (a+b)≤l:=by
 by_cases h:a+b=0
 ·rw[h,show d (0:E)=0 by simp[spatialDegree]]
  exact az
 exact (ukm h).trans (max_le ha hb)

private theorem smallMul (a b:E) (l:ℤ) (z:0≤l) (ha:d a+d b≤l):d (a*b)≤l:=by
 by_cases h:a=0
 ·rw[h,zero_mul,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 by_cases u:b=0
 ·rw[u,mul_zero,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 rwa[uc8 h u]

private theorem trunc (lam:E) (eq:lam=ι (C (Ndom.coeff 1))):
  ∃ L:E,L≠0 ∧ d L=1048576 ∧ d (δ L)≤0 ∧ ι Ndom=L^2+lam*ι X:=by
 obtain ⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=Ndom_decomp
 have he:Ndom.coeff 1=c₀:=C_injective (ue4.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι Ndom=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,←map_pow planeMap (C μ),←C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι Ndom)=2097152:=by rw[spatialDegree_algebraMap,udu];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,uc8 (nz _ (C_ne_zero.mpr ue4.2.1)) (nz _ X_ne_zero),
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι Ndom) by omega)
 have lr:lam*ι X+ι Ndom=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[udA ln] at ep
 refine ⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[ufR,uhJ,ugO,
  ufU,ufU,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp

private theorem uBUA (A B C₀ V M R:E) (a t k:ℤ)
  (an:A≠0) (bn:B≠0) (mn:M≠0) (rn:R≠0) (ad:d A=a) (md:d M=2097152)
  (bc:d B≤2097150+t) (cc:d C₀≤4194300+t) (rd:k=a+2*d R)
  (ac:0≤a) (ah:a≤82000) (th:t≤275000) (kl: -50000≤k) (kh:k≤25000)
  (form:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0 ∧ 4*d V=6291456+2*k-2*a:=by
 have nn:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have high:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[uc8 (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   uc8 an (pow_ne_zero 3 mn),udA mn,udA rn]
  omega
 have vn:V≠0:=by
  intro h
  rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at form
  rw[form] at cc
  omega
 have left:d (A*V^4)=a+4*d V:=by rw[uc8 an (pow_ne_zero 4 vn),udA vn,ad];rfl
 have middle:d (B*V^2)≤2097150+t+2*d V:=by
  rw[uc8 bn (pow_ne_zero 2 vn),udA vn]
  omega
 refine ⟨vn,?_⟩
 rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 ·have lo:=smallPlus (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus nn (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[form] at cc
  omega
 ·exact h
 ·have lo:=smallPlus (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero an (pow_ne_zero 4 vn))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[form,add_assoc,add_comm (A*V^4)] at cc
  omega
/-- The derivative of the product with the leading coefficient cannot be
small when the two Wronskian summands have different degrees. -/
private theorem first (A P V H C₀:E) (a t k:ℤ)
  (an:A≠0) (pn:P≠0) (vn:V≠0)
  (ad:d A=a) (pd:d P=2097152+k) (vd:1506800≤d V)
  (cc:d C₀≤4194300+t) (h0:d H≤5242874+t)
  (th:t≤275000) (tl:188000≤t) (ah:a≤82000) (kl: -50000≤k) (al:0≤a)
  (wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0 ∧ 4+2*k+d V-t≤d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[uc8 (pow_ne_zero 2 pn) vn,udA pn];omega
 have low:=smallMul A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=smallMul C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=ukm (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[←wr] at e
 refine ⟨nn,?_⟩
 omega

private theorem uCNq (U Q M W L g lam:E) (a k:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1506800≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (ack: -50000≤a+k) (dd:1048576+a+k<d (δ U)) (dh:d (δ U)≤1324000)
  (wd:d W=a+k) (ah:a≤82000) (kh:k≤25000)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)≤(2097152+k+a))
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0 ∧ 1048576+d (δ U)≤d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0 ∧ d (δ U)≤d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=uc8 qn du
  by_cases q0:δ Q=0
  ·rw[q0,zero_mul,zero_add]
   exact ⟨qq,by omega⟩
  have positive:=pq q0
  have he:=uc8 q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact ⟨v.1,by omega⟩
 have lo:=smallMul lam W 107000 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=uc8 ln e.1
 have small':=smallMul (δ L) (M*W+Q*U) (2097152+k+a) (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[ufR,ugO,gd,uhJ,zero_mul,mul_zero,zero_add,zero_add,
  ugO,ufR,ugO,md,flat,mul_zero,add_zero,
  ugO]
 exact ⟨v.1,by omega⟩

private theorem last (U Q M W L g lam A C₀:E) (a t k v:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1506800≤d U) (qd:0≤d Q) (qh:d Q≤180000)
  (dd:4+2*k+v-t≤d (δ U)) (dh:d (δ U)≤1324000)
  (wd:d W=a+k) (ah:a≤82000) (kh:k≤25000) (kl: -50000≤k)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q))
  (ad:d A=a) (ac:0≤a) (an:A≠0) (cc:d C₀≤4194300+t)
  (th:t≤275000) (tl:188000≤t) (vd:1506800≤v) (ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576≤3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=uCNq U Q M W L g lam a k un qn ln du ud qd qh (by omega)
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,uhJ]
  simp
 have derived:=ujh B dn
 have l:=smallMul lam (A^3) (3*a) (by omega) (by rw[udA an];omega)
 have ll:=smallMul (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=smallMul lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)≤2*(2097152+k+a):=by
  rw[pow_two]
  exact smallMul _ _ _ (by omega) (by omega)
 have rr:=smallMul (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=smallPlus _ _ (3*a+4194300+t) (by omega) ll rr
 rw[←sq,udA bn] at res
 change 1048576+d (δ U)≤d (δ B) at dh'
 omega


private theorem folded (A B C₀ V M R Q W L g lam:E)
  (ff:M=L^2+lam*ι X) (gl:g^2=lam) (form:C₀=A*V^4+B*V^2+A*M^3*R^4)
  (w:W^2=A^4*lam*R^4) (q:Q^2*M=lam*(A*B)):
  (g*(A*V)^2+L*(M*W+Q*(A*V)))^2=
    lam*A^3*C₀+lam*ι X*(M*W+Q*(A*V))^2:=by
 have l:L^2=M+lam*ι X:=by rw[ff,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aux:M*(M*W+Q*(A*V))^2=lam*A^3*(B*V^2+A*M^3*R^4):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,w]
  linear_combination (A*V)^2*q
 rw[add_pow_char _ _ 2,mul_pow,gl,mul_pow L,l,add_mul,aux,form]
 ring

/-- An extra degree constraint from the even part of the pure quartic.
The large derivative comes from the Wronskian with the constant term. -/
theorem bound {D:ubN} {s:ubh D} {p q r:K[X]}
  (data:NativePureSquareData s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.W_F:ℤ)-5242874=t) (kd:d data.rootK=k)
  (ah:a≤82000) (tl:188000≤t) (th:t≤275000) (kl: -50000≤k) (kh:k≤25000):
  1048576≤3*t+4*a-5*k:=by
 let A:=ι (D.gj 2)
 let B:=ι (D.gj 1)
 let C₀:=ι (D.gj 0)
 let M:=ι Ndom
 let P:=ι p
 let Q:=ι q
 let V:=planeValue s
 let U:=A*V
 let W:=A*data.rootK
 let lam:=ι (C (Ndom.coeff 1))
 have ac:0≤a:=by omega
 have an:A≠0:=nz _ D.ucc
 have mn:M≠0:=nz _ (fun h=>by have e:=udu;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,udu];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[ufU,ue4.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B≤2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.uh3 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at f
  omega
 have cc:d C₀≤4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.uh3 0
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0≤d Q:=by dsimp only[Q];rw[spatialDegree_algebraMap];positivity
 have qh:d Q≤180000:=by
  have h:=data.q_degree bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[spatialDegree_algebraMap] at bc ⊢
  omega
 obtain ⟨γ,hγ,kform⟩:=data.root_form
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1 (by rw[←hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[←map_pow,←C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[←kd,kform,uc8 an (pow_ne_zero _ (mul_ne_zero gn data.R_ne)),
    udA (mul_ne_zero gn data.R_ne),uc8 gn data.R_ne,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=uBUA A B C₀ V M data.R a t k an (nz _ bn) mn data.R_ne Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1506800≤d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[uc8 an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[uc8 an data.rootK_ne,Ad,kd]
 have pEq:P=M*data.rootK+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.rootK^2:=by
   have e:=data.det
   rw[data.centre] at e
   exact e
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.rootK+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=uc8 mn data.rootK_ne
 have low:=uc8 Qn vn
 have pp:=plus (mul_ne_zero mn data.rootK_ne) (show d (Q*V)<d (M*data.rootK) by omega)
 rw[add_comm,←pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))≤5242874+t:=by
  rw[spatialDegree_algebraMap,ujX]
  have z:=D.ulA 0
  change 2*(D.Pj 0).natDegree≤D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=uy7 s 2 0
  rw[←p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[us8 s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)≤1324000:=by
  dsimp only[U,A]
  rw[us8 s 2,spatialDegree_algebraMap,ujX]
  have z:=D.ulA 2
  change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,uc8 pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.rootK=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,uhJ]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.q_form
  unfold udN at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain ⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0→0≤d (δ Q):=by
  intro _
  dsimp only[Q];rw[ufU,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (uhJ _) pq Ad ac an cc th tl vd ve
 apply folded A B C₀ V M data.R Q W L _ lam ff (by rw[←pow_mul];exact ge) data.quartic _ prod
 rw[ws,←ge]
 ring

end ProximityPrize.SubmissionBinaryLower.ubQ.uAog
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucP uby
open ubQ ucB ucb ucZ
open ucg uea
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
def uBCV (t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂≤289395→0≤f₁→(241132≤f₁∨e₂-z≤f₁)→
 2730*z+2158*(n+m+e₂)+972*v≤1017832990+14*f₁ ∧
 1076029767918+761999*z≤4000000*t+7374062*n+3669377*m-3862504*v+7115*f₁-33241*e₂
structure PureSquareRows (t n m v z exc:ℤ) where
  k : ℤ
  a : ℤ
  apos : 0≤a
  res : 10*k-2*a≤8*t-2097176
  lower : exc-n≤k
  finite : 3*a≤10*k+9*(n+m)+4*n-27*v
  parity : 3*a≤11*k+6*(n+m)+8*n-27*v
  joint : 3*a+2*z≤11*k+8*(n+m)+8*n-27*v
  den : z≤k+2*n
  cross : 1000*t+1200*(n+m)≤297500000+1090*v+68*z
  short41b : 1000*t+1278*(2*n+m)≤317867000+1210*v
  degree : a≤82000→188000≤t→t≤275000→ -50000≤k→k≤25000→1048576≤3*t+4*a-5*k

def uAQ9 (D:ubN):Prop:=
  uBCV ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card ∧
  Nonempty (PureSquareRows ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.denominator (D.gj 2)).natDegree (ujU D).card)
private theorem uDAs {D:ubN} {s:ubh D} {p q r:K[X]}
  (data:NativePureSquareData s p q r):
  10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176:=by
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
 have mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.ucc
 have rr:=nz _ D.ResY_ne_zero
 have lam:=nz _ (C_ne_zero.mpr ue4.2.1)
 have e:=congrArg spatialDegree data.resultant_eq
 rw[uc8 (mul_ne_zero rr a) lam,uc8 rr a,
  uc8 (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
  udA (nz _ mn),udA data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,udu] at e
 have lo:=D.hWF_lo
 have hi:=D.uAGZ
 change 5242875≤ D.W_F+1 at lo
 change D.ResY.natDegree≤8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
 clear * - e hi lo;omega
private theorem uDAj (k a t n m v z exc:ℤ) (ht:0≤t) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (apos:0≤a) (resultant:10*k-2*a≤8*t-2097176) (lower:exc-n≤k)
  (finite:3*a≤10*k+9*(n+m)+4*n-27*v)
  (parity71:3*a≤11*k+6*(n+m)+8*n-27*v) (joint72:3*a+2*z≤11*k+8*(n+m)+8*n-27*v) (den:z≤ k+2*n)
  (short:1000*t+1300*(2*n+m)≤318949000+1197*v)
  (hc:1000*t+1200*(n+m)≤297500000+1090*v+68*z)
  (degree:a≤82000→188000≤t→t≤275000→ -50000≤k→k≤25000→1048576≤3*t+4*a-5*k):
  uBCV t n m v z exc:=by
 intro e₂ f₁ sz nn eq high nf cash
 subst e₂
 rcases cash with fee|fee <;> constructor
 all_goals
  first
  | linarith
  | (by_contra! bad
     have hi:a≤82000:=by linarith
     have lo:188000≤t:=by linarith
     have th:t≤275000:=by linarith
     have kl: -50000≤k:=by linarith
     have kh:k≤25000:=by linarith
     have h:=degree hi lo th kl kh
     linarith)

theorem uDAn {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (low:LowRepresentative d)
  (geom:ujF.Geometry f)
  (s:ubh d.D) (p0:s.P0=0) (bn:d.D.gj 1≠0)
  (flat:rationalDerivative (udN d.D)=0) (cross:upf d.D):
  uAQ9 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  uCWM d low geom s p0 bn flat cross
 have lower:=data.uDIL bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 have parity71:=data.uCDU bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at parity71
 have joint72:=data.uCDT bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at joint72
 have zle:=data.uCcB bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at finite
 have hlow:=d.D.hWF_lo
 norm_num[wY] at hlow
 have counts:=ueQ d (d.orders ▸ low.orderCap)
 let t:ℤ:=(d.D.W_F:ℤ)-5242874
 let a:ℤ:=(d.D.gj 2).natDegree
 let k:=spatialDegree data.rootK
 let n:ℤ:=d.D.n0
 let m:ℤ:=d.D.n1
 let v:ℤ:=d.D.n3
 let z:ℤ:=(uby.denominator (d.D.gj 2)).natDegree
 let exc:ℤ:=(ujU d.D).card
 have apos:0≤a:=Int.natCast_nonneg _
 have res:10*k-2*a≤8*t-2097176:=uDAs data
 have price22:1000*t+1177*(n+m)≤292500000+1094*v+83*z:=by
  unfold upf at cross
  unfold t n m v z
  clear * - hlow cross
  omega
 have sh:1000*t+1300*(2*n+m)≤318949000+1197*v:=by
  unfold t n m v
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
  have h:=geom.short39
  clear * - h
  omega
 have sh41:1000*t+1278*(2*n+m)≤317867000+1210*v:=by
  unfold t n m v
  rw[d.weight,counts.1,counts.2.1,counts.2.2.2]
  have h:=geom.short41b
  clear * - h
  omega
 have hc:1000*t+1200*(n+m)≤297500000+1090*v+68*z:=by
  have par22:3*a≤11*k+6*(n+m)+8*n-27*v:=parity71
  have den22:z≤k+2*n:=zle
  have hn22:0≤n:=Int.natCast_nonneg _
  have hm22:0≤m:=Int.natCast_nonneg _
  linarith only[price22,res,par22,den22,sh,hn22,hm22]
 have degree:=uAog.bound data bn qn p2 r2 a t k rfl rfl rfl
 refine ⟨uDAj k a t n m v z exc (by unfold t;omega) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) apos res lower finite parity71 joint72 zle sh hc degree,?_⟩
 exact ⟨⟨k,a,apos,res,lower,finite,parity71,joint72,zle,hc,sh41,degree⟩⟩

end ProximityPrize.SubmissionBinaryLower.uxZ
end UnitPureBudget65
end ProofsPureBudget65


