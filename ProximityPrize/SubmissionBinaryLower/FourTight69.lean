import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section ProofsPureBudget65
section UnitCrossExtra66
namespace ProximityPrize.SubmissionBinaryLower.dgP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem mGA:oN 1048575 2750 15221 2751 = ![3785376,6939856000,0,7276956035272000,15010541061757318000,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:oN 1048575 2750 15221 15221 = ![38084111,315131142460,0,330438587082879000,3384825916090918217875,0,0,0]:=by
 apply Iq 1048575 2750 15221 2751 6235 0 2750 0 2751 0 0 (by decide) _ _ mGA
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:oN 1048575 2750 15221 15222 = ![38086861,315173000210,0,330482478069305375,3385493980795314071750,0,0,0]:=by
 rw[show (15222:ℕ)=15221+1 by decide,Xp,ulX]
 decide+kernel
theorem Vi:oN 1048575 2750 15221 17972 = ![41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000]:=by
 apply Iq 1048575 2750 15221 15222 1375 1 2750 2 2748 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem lqo:oN 1048575 2749 15217 2750 = ![3782625,6932290750,0,7269023307035875,14988726059107974250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:oN 1048575 2749 15217 15218 = ![38063391,314893555228,0,330189459096710491,3381597436538612702278,0,0,0]:=by
 apply Iq 1048575 2749 15217 2750 6234 0 2749 0 2750 0 0 (by decide) _ _ lqo
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:oN 1048575 2749 15217 17966 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 apply Iq 1048575 2749 15217 15218 1374 1 2748 2 2748 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 2749 15217 17967 = ![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=by
 rw[show (17967:ℕ)=17966+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,739,10728829904,168,169,427677,7595267934,(if q=1 then 18322000686 else 32847469698),0,0⟩
theorem aqQ(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 5133 26221 28163243189 237092528 q (781462355*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem k3j:rankKerD 5133 2750=56533368161/\tH 5133 2750=250390656904918:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem k3i:rankKerD 5133 2749=56517351214/\tH 5133 2749=250297018635332:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem k3k:rankKerD 5134 2750=56557827670/\tH 5134 2750=250535627561365:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem hAt:rankKerD 5132 2749=56492904722/\tH 5132 2749=250152157140013:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem k3y:rankKerD 6533 2750=96163810061/\tH 6533 2750=513685424090718:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem k3x:rankKerD 6530 2749=96038890535/\tH 6530 2749=512792276262385:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.dgP
namespace ProximityPrize.SubmissionBinaryLower.dgP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ :=
 ⟨5133,2750,1274,1400,1,15221,26221,28166393189,237099277,781346855,781462355,5936200000000000000,true,188145687639,3,
  ⟨true,737,10925119700,165,169,427677,7576378315,18499400863,0,0⟩,⟨true,737,10925119700,165,169,427677,7576378315,33211714868,0,0⟩,
  41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000,
  41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250,
  56533368161,250390656904918,56517351214,250297018635332,56492904722,250152157140013,56557827670,250535627561365,56492904722,250152157140013,92155549028,484669152531912,92065433410,484039005135260,96163810061,513685424090718,96038890535,512792276262385⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3j,k3i,hAt,k3k,hAt,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),k3y,k3x⟩
private theorem Xj:tT.agN 18843941325 2750 18838698450 2749 20500481281 (-2548) 252 (-2546)=true:=by decide+kernel
private theorem acz:tT.DN 1 5 0 (-9505733976325494421436) 32692653917490763 76395630645038666 38193541283635920 (-36421546962899898) 3485443979848 (-2954406776807750)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-9506370566455092557530) 32692652369340796 76395983811634254 38193896259271916 (-36419783570306464) 3839857283850 (-2954534954233500)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-9506871207569624884155) 32692524191915046 76396340292759254 38194252740396916 (-36419818826681464) 4196058596350 (-2954278459475750)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-19011467940485662664548) 65385307793139635 152791261192302362 76387082518389854 (-72843093879185608) 6970887955292 (-5908813549834250)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-19012741120744858936736) 65385304696839701 152791967525493538 76387792469661846 (-72839567093998740) 7679714563296 (-5909069904685750)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-19013742402973923589986) 65385048341988201 152792680487743538 76388505431911846 (-72839637606748740) 8392117188296 (-5908556915170250)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (row:290797*1000000<=1000000*t+2336795*n₀+1168273*n₁-1114047*n₃-90374*tau+119*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply sN.agm Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acz];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acC];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acA];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acD];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acB];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acE];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:Xo f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.dgP
end UnitCrossExtra66
section UnitPureBudget65
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.hEh
open Polynomial ubl lY uu7
open Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "ι" => ji
local notation "δ" => rationalDerivative
local notation "d" => jO
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private theorem nz(p:K[X])(pn:p≠0):ι p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private theorem plus{a b:E}(bn:b≠0)(h:d a<d b):
  a+b≠0/\d (a+b)=d b:=by
 by_cases az:a=0
 ·simpa only[az,zero_add] using And.intro bn (rfl:d b=d b)
 exact usV az bn h
private theorem erm(a b:E)(l:ℤ)(az:0<=l)(ha:d a<=l)(hb:d b<=l):d (a+b)<=l:=by
 by_cases h:a+b=0
 ·rw[h,show d (0:E)=0 by simp[jO]]
  exact az
 exact(ukm h).trans (max_le ha hb)
private theorem bO5(a b:E)(l:ℤ)(z:0<=l)(ha:d a+d b<=l):d (a*b)<=l:=by
 by_cases h:a=0
 ·rw[h,zero_mul,show d (0:E)=0 by simp[jO]]
  exact z
 by_cases u:b=0
 ·rw[u,mul_zero,show d (0:E)=0 by simp[jO]]
  exact z
 rwa[EU h u]
private theorem trunc(lam:E)(eq:lam=ι (C (jF.coeff 1))):
  ∃ L:E,L≠0/\d L=1048576/\d (δ L)<=0 /\ ι jF=L^2+lam*ι X:=by
 obtain⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=cbA
 have he:jF.coeff 1=c₀:=C_injective (ue4.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι jF=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,<-map_pow ji (C μ),<-C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι jF)=2097152:=by rw[spatialDegree_algebraMap,UZ];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,EU (nz _ (C_ne_zero.mpr ue4.2.1)) (nz _ X_ne_zero),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι jF) by omega)
 have lr:lam*ι X+ι jF=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[El ln] at ep
 refine⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[ufR,uhJ,TA,
  ufU,ufU,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp
private theorem lh5(A B C₀ V M R:E)(a t k:ℤ)
  (an:A≠0)(bn:B≠0)(mn:M≠0)(rn:R≠0)(ad:d A=a)(md:d M=2097152)
  (bc:d B<=2097150+t)(cc:d C₀<=4194300+t)(rd:k=a+2*d R)
  (ac:0<=a)(ah:a<=90000)(th:t<=278000)(kl: -53000<=k)(kh:k<=30000)
  (form:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0/\4*d V=6291456+2*k-2*a:=by
 have nn:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have high:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[EU (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   EU an (pow_ne_zero 3 mn),El mn,El rn]
  omega
 have vn:V≠0:=by
  intro h
  rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at form
  rw[form] at cc
  omega
 have left:d (A*V^4)=a+4*d V:=by rw[EU an (pow_ne_zero 4 vn),El vn,ad];rfl
 have middle:d (B*V^2)<=2097150+t+2*d V:=by
  rw[EU bn (pow_ne_zero 2 vn),El vn]
  omega
 refine⟨vn,?_⟩
 rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 ·have lo:=erm (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus nn (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[form] at cc
  omega
 ·exact h
 ·have lo:=erm (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero an (pow_ne_zero 4 vn))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[form,add_assoc,add_comm (A*V^4)] at cc
  omega
private theorem first(A P V H C₀:E)(a t k:ℤ)
  (an:A≠0)(pn:P≠0)(vn:V≠0)
  (ad:d A=a)(pd:d P=2097152+k)(top:1048570+a+t<2*k+d V)
  (cc:d C₀<=4194300+t)(h0:d H<=5242874+t)
  (th:t<=278000)(tl:183000<=t)(ah:a<=90000)(kl: -53000<=k)(al:0<=a)
  (wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0/\4+2*k+d V-t<=d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[EU (pow_ne_zero 2 pn) vn,El pn];omega
 have low:=bO5 A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=bO5 C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=ukm (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[<-wr] at e
 refine⟨nn,?_⟩
 omega
private theorem lXk(U Q M W L g lam:E)(a k:ℤ)
  (un:U≠0)(qn:Q≠0)(ln:L≠0)(du:δ U≠0)
  (ud:1546000<=d U)(qd:0<=d Q)(qh:d Q<=184000)
  (ack: -53000<=a+k)(dd:1048576+a+k<d (δ U))(dh:d (δ U)<=1327000)
  (wd:d W=a+k)(ah:a<=90000)(kh:k<=30000)
  (ld:d L=1048576)(sd:d (δ L)<=0)(md:δ M=lam)(lc:d lam=0)
  (small:d (M*W+Q*U)<=(2097152+k+a))
  (flat:δ W=0)(gd:δ g=0)
  (pq:δ Q≠0->0<=d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0/\1048576+d Q+d (δ U)<=d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0/\d Q+d (δ U)<=d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=EU qn du
  by_cases q0:δ Q=0
  ·rw[q0,zero_mul,zero_add]
   exact⟨qq,by omega⟩
  have positive:=pq q0
  have he:=EU q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact⟨v.1,by omega⟩
 have lo:=bO5 lam W 120000 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=EU ln e.1
 have small':=bO5 (δ L) (M*W+Q*U) (2097152+k+a) (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[ufR,TA,gd,uhJ,zero_mul,mul_zero,zero_add,zero_add,
  TA,ufR,TA,md,flat,mul_zero,add_zero,
  TA]
 exact⟨v.1,by omega⟩
private theorem last(U Q M W L g lam A C₀:E)(a t k v:ℤ)
  (un:U≠0)(qn:Q≠0)(ln:L≠0)(du:δ U≠0)
  (ud:1546000<=d U)(qd:0<=d Q)(qh:d Q<=184000)
  (dd:4+2*k+v-t<=d (δ U))(dh:d (δ U)<=1327000)
  (wd:d W=a+k)(ah:a<=90000)(kh:k<=30000)(kl: -53000<=k)
  (ld:d L=1048576)(sd:d (δ L)<=0)(md:δ M=lam)(lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0)(gd:δ g=0)
  (pq:δ Q≠0->0<=d (δ Q))
  (ad:d A=a)(ac:0<=a)(an:A≠0)(cc:d C₀<=4194300+t)
  (th:t<=278000)(tl:183000<=t)(vd:1501000<=v)(ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576+2*d Q<=3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain⟨dn,dh'⟩:=lXk U Q M W L g lam a k un qn ln du ud qd qh (by omega)
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,uhJ]
  simp
 have derived:=ujh B dn
 have l:=bO5 lam (A^3) (3*a) (by omega) (by rw[El an];omega)
 have ll:=bO5 (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=bO5 lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)<=2*(2097152+k+a):=by
  rw[pow_two]
  exact bO5 _ _ _ (by omega) (by omega)
 have rr:=bO5 (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=erm _ _ (3*a+4194300+t) (by omega) ll rr
 rw[<-sq,El bn] at res
 change 1048576+d Q+d (δ U)<=d (δ B) at dh'
 omega
private theorem i8q(A B C₀ V M R Q W L g lam:E)
  (ff:M=L^2+lam*ι X)(gl:g^2=lam)(form:C₀=A*V^4+B*V^2+A*M^3*R^4)
  (w:W^2=A^4*lam*R^4)(q:Q^2*M=lam*(A*B)):
  (g*(A*V)^2+L*(M*W+Q*(A*V)))^2=
   lam*A^3*C₀+lam*ι X*(M*W+Q*(A*V))^2:=by
 have l:L^2=M+lam*ι X:=by rw[ff,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aux:M*(M*W+Q*(A*V))^2=lam*A^3*(B*V^2+A*M^3*R^4):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,w]
  linear_combination (A*V)^2*q
 rw[add_pow_char _ _ 2,mul_pow,gl,mul_pow L,l,add_mul,aux,form]
 ring
theorem bound{D:kA}{s:pX D}{p q r:K[X]}
  (data:aWz s p q r)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ)(ad:((D.gj 2).natDegree:ℤ)=a)(td:(D.W_F:ℤ)-5242874=t)(kd:d data.rootK=k)
  (ah:a<=90000)(tl:183000<=t)(th:t<=278000)(kl: -53000<=k)(kh:k<=30000)(nwl:2*t+3*a-5*k<=1048578):
  1048576+2*d (ι q)<=3*t+4*a-5*k:=by
 let A:=ι (D.gj 2)
 let B:=ι (D.gj 1)
 let C₀:=ι (D.gj 0)
 let M:=ι jF
 let P:=ι p
 let Q:=ι q
 let V:=Ec s
 let U:=A*V
 let W:=A*data.rootK
 let lam:=ι (C (jF.coeff 1))
 have ac:0<=a:=by omega
 have an:A≠0:=nz _ D.GV
 have mn:M≠0:=nz _ (fun h=>by have e:=UZ;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,UZ];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[ufU,ue4.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B<=2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at f
  omega
 have cc:d C₀<=4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.uh3 0
  change (D.gj 0).natDegree<=D.W_F+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0<=d Q:=by dsimp only[Q];rw[spatialDegree_algebraMap];positivity
 have qh:d Q<=184000:=by
  have h:=data.fTJ bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[spatialDegree_algebraMap] at bc ⊢
  omega
 obtain⟨γ,hγ,kform⟩:=data.root_form
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1 (by rw[<-hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[<-map_pow,<-C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[<-kd,kform,EU an (pow_ne_zero _ (mul_ne_zero gn data.am0)),
    El (mul_ne_zero gn data.am0),EU gn data.am0,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain⟨vn,ve⟩:=lh5 A B C₀ V M data.R a t k an (nz _ bn) mn data.am0 Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1501000<=d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[EU an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[EU an data.rootK_ne,Ad,kd]
 have pEq:P=M*data.rootK+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.rootK^2:=by
   have e:=data.det
   rw[data.centre] at e
   exact e
  apply(sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.rootK+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=EU mn data.rootK_ne
 have low:=EU Qn vn
 have pp:=plus (mul_ne_zero mn data.rootK_ne) (show d (Q*V)<d (M*data.rootK) by omega)
 rw[add_comm,<-pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))<=5242874+t:=by
  rw[spatialDegree_algebraMap,ujX]
  have z:=D.ulA 0
  change 2*(D.Pj 0).natDegree<=D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=uy7 s 2 0
  rw[<-p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[us8 s 2]
  exact h
 obtain⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd (by omega) cc hr th tl ah kl ac wr
 have dh:d (δ U)<=1327000:=by
  dsimp only[U,A]
  rw[us8 s 2,spatialDegree_algebraMap,ujX]
  have z:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.W_F-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,EU pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.rootK=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,uhJ]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.q_form
  unfold St at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0->0<=d (δ Q):=by
  intro _
  dsimp only[Q];rw[ufU,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (uhJ _) pq Ad ac an cc th tl vd ve
 apply i8q A B C₀ V M data.R Q W L _ lam ff (by rw[<-pow_mul];exact ge) data.quartic _ prod
 rw[ws,<-ge]
 ring
end ProximityPrize.SubmissionBinaryLower.ubQ.hEh
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl lY Hv sY
open ubQ Fl ucb ucZ
open ucg uea
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
def hPa(t n m v z exc:ℤ):Prop:=
 ∀ e₂ f₁:ℤ,0<=z->0<=e₂->e₂=exc->e₂<=299640->0<=f₁->(241132<=f₁\/e₂-z<=f₁)->
 2730*z+2158*(n+m+e₂)+972*v<=1017832990+14*f₁ /\
 1076029767918+761999*z<=4000000*t+7374062*n+3669377*m-3862504*v+7115*f₁-33241*e₂
structure ifJ (t n m v z exc:ℤ) where
 k:ℤ
 a:ℤ
 apos:0<=a
 res:10*k-2*a<=8*t-2097176
 lower:exc-n<=k
 finite:3*a<=10*k+9*(n+m)+4*n-27*v
 agX:3*a<=11*k+6*(n+m)+8*n-27*v-2*exc
 joint:3*a+2*z<=11*k+8*(n+m)+8*n-27*v
 den:z<=k+2*n
 ab7:1000*t+1200*(n+m)<=298100000+1090*v+68*z
 short41b:1000*t+1278*(2*n+m)<=319555000+1210*v
 degree:a<=90000->183000<=t->t<=278000-> -53000<=k->k<=30000->1048576<=3*t+3*a+z-5*k
def flr(D:kA):Prop:=
  hPa ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (sY.denominator (D.gj 2)).natDegree (ujU D).card /\
  Nonempty (ifJ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (sY.denominator (D.gj 2)).natDegree (ujU D).card)
private theorem mg7{D:kA}{s:pX D}{p q r:K[X]}
  (data:aWz s p q r):
  10*jO data.rootK-2*((D.gj 2).natDegree:ℤ)<=8*((D.W_F:ℤ)-5242874)-2097176:=by
 have nz (P:K[X])(pn:P≠0):ji P≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
 have mn:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.GV
 have rr:=nz _ D.aQX
 have lam:=nz _ (C_ne_zero.mpr ue4.2.1)
 have e:=congrArg jO data.resultant_eq
 rw[EU (mul_ne_zero rr a) lam,EU rr a,
  EU (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
  El (nz _ mn),El data.rootK_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,natDegree_C,UZ] at e
 have lo:=D.hWF_lo
 have hi:=D.di5
 change 5242875<=D.W_F+1 at lo
 change D.ResY.natDegree<=8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
 clear*-e hi lo;omega
private theorem mg0(k a t n m v z exc:ℤ)(ht:0<=t)(hn:0<=n)(hm:0<=m)(hv:0<=v)
  (apos:0<=a)(resultant:10*k-2*a<=8*t-2097176)(lower:exc-n<=k)
  (finite:3*a<=10*k+9*(n+m)+4*n-27*v)
  (parity71:3*a<=11*k+6*(n+m)+8*n-27*v)(joint72:3*a+2*z<=11*k+8*(n+m)+8*n-27*v)(den:z<=k+2*n)
  (short:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (hc:1000*t+1200*(n+m)<=298100000+1090*v+68*z)
  (degree:a<=82000->188000<=t->t<=275000-> -50000<=k->k<=25000->1048576<=3*t+4*a-5*k):
  hPa t n m v z exc:=by
 intro e₂ f₁ sz nn eq high nf cash
 subst e₂
 rcases cash with kO|kO<;>constructor
 all_goals
  first
  | linarith
  | (by_contra! jR
     have hi:a<=82000:=by linarith
     have lo:188000<=t:=by linarith
     have th:t<=275000:=by linarith
     have kl: -50000<=k:=by linarith
     have kh:k<=25000:=by linarith
     have h:=degree hi lo th kl kh
     linarith)
private theorem degree81 {F:Type*} [Field F] [CharP F 2]
    (a b q:F[X])(an:a≠0)(qn:q≠0)(q2:q^2=(a*b).derivative):
    (a.natDegree:ℤ)-(sY.denominator a).natDegree<=2*q.natDegree:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have l:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have r:g∣a.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gd:g∣q^2:=by
  rw[q2,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_left l _)
 have hi:=natDegree_le_of_dvd gd (pow_ne_zero 2 qn)
 have gn:g≠0:=fun e=>an (by simpa[e] using l)
 have eq:g*sY.denominator a=a:=EuclideanDomain.mul_div_cancel' gn l
 have ef:=congrArg natDegree eq
 rw[natDegree_mul gn (sY.uta _ an).1] at ef
 rw[natDegree_pow] at hi
 omega
theorem mg3{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(low:ami d)
  (geom:ujF.aUK f)
  (s:pX d.D)(p0:s.P0=0)(bn:d.D.gj 1≠0)
  (flat:rationalDerivative (St d.D)=0)(ab7:upf d.D):
  flr d.D:=by
 obtain⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  l2a d low geom s p0 bn flat ab7
 have lower:=data.mlc bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 have parity80:=data.lO2 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at parity80
 have parity71:3*((d.D.gj 2).natDegree:ℤ)<=11*jO data.rootK+6*((d.D.n0:ℤ)+d.D.n1)+8*d.D.n0-27*d.D.n3:=by clear*-parity80;omega
 have joint72:=data.lO1 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at joint72
 have zle:=data.l7f bn qn p2 q2 r2 low.orderCap d.primitiveFibre
 rw[Nat.cast_add] at finite
 have hlow:=d.D.hWF_lo
 norm_num[wY] at hlow
 have afE:=ueQ d (d.orders ▸ low.orderCap)
 let t:ℤ:=(d.D.W_F:ℤ)-5242874
 let a:ℤ:=(d.D.gj 2).natDegree
 let k:=jO data.rootK
 let n:ℤ:=d.D.n0
 let m:ℤ:=d.D.n1
 let v:ℤ:=d.D.n3
 let z:ℤ:=(sY.denominator (d.D.gj 2)).natDegree
 let exc:ℤ:=(ujU d.D).card
 have apos:0<=a:=Int.natCast_nonneg _
 have res:10*k-2*a<=8*t-2097176:=mg7 data
 have price22:1000*t+1177*(n+m)<=294074000+1094*v+83*z:=by
  unfold upf at ab7
  unfold t n m v z
  clear*-hlow ab7
  omega
 have sh:1000*t+1300*(2*n+m)<=320796000+1197*v:=by
  unfold t n m v
  rw[d.weight,afE.1,afE.2.1,afE.2.2.2]
  have h:=geom.short39
  clear*-h
  omega
 have sh41:1000*t+1278*(2*n+m)<=319555000+1210*v:=by
  unfold t n m v
  rw[d.weight,afE.1,afE.2.1,afE.2.2.2]
  have h:=geom.short41b
  clear*-h
  omega
 have hc:1000*t+1200*(n+m)<=298100000+1090*v+68*z:=by
  have par22:3*a<=11*k+6*(n+m)+8*n-27*v:=parity71
  have den22:z<=k+2*n:=zle
  have hn22:0<=n:=Int.natCast_nonneg _
  have hm22:0<=m:=Int.natCast_nonneg _
  have joint22:3*a+2*z<=11*k+8*(n+m)+8*n-27*v:=joint72
  linarith only[price22,joint22,res,par22,den22,sh,hn22,hm22]
 have degree:=hEh.bound data bn qn p2 r2 a t k rfl rfl rfl
 have nRs:((Q.natDegree:ℤ))=jO (ji Q):=by rw[spatialDegree_algebraMap]
 have dg:a-z<=2*(Q.natDegree:ℤ):=degree81 _ _ _ d.D.GV qn q2
 refine⟨mg0 k a t n m v z exc (by unfold t;omega) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) apos res lower finite parity71 joint72 zle sh hc (fun ha tl th kl kh=>by
     have key:=degree (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     clear*-key nRs
     omega),?_⟩
 exact⟨⟨k,a,apos,res,lower,finite,parity80,joint72,zle,hc,sh41,fun ha tl th kl kh=>by
   have m0:0<=m:=Int.natCast_nonneg _
   have nn:0<=exc:=Int.natCast_nonneg _
   have hp:3*a<=11*k+6*(n+m)+8*n-27*v:=parity71
   have zl:z<=k+2*n:=zle
   have ll:exc-n<=k:=lower
   have range:2*t+3*a-5*k<=1048578:=by linarith only[hc,m0,nn,hp,zl,ll,ha,kl]
   have key:=degree ha tl th kl kh range
   clear*-key nRs dg
   omega⟩⟩
end ProximityPrize.SubmissionBinaryLower.uxZ
end UnitPureBudget65
end ProofsPureBudget65
