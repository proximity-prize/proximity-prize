import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section ProofsPureBudget65
section UnitCrossExtra66
namespace ProximityPrize.SubmissionBinaryLower.uAC2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem LC:PU 1048575 2750 15221 2751=![3785376,6939856000,0,7276956035272000,15010541061757318000,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2750 15221 15221=![38084111,315131142460,0,330438587082879000,3384825916090918217875,0,0,0]:=AGB LC (by decide+kernel)
private theorem ulY:PU 1048575 2750 15221 15222=![38086861,315173000210,0,330482478069305375,3385493980795314071750,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2750 15221 17972=![41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000]:=AI6 ulY (by decide+kernel)
private theorem L6:PU 1048575 2749 15217 2750=![3782625,6932290750,0,7269023307035875,14988726059107974250,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2749 15217 15218=![38063391,314893555228,0,330189459096710491,3381597436538612702278,0,0,0]:=AGB L6 (by decide+kernel)
private theorem ulT:PU 1048575 2749 15217 17966=![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2749 15217 17967=![41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250]:=AG9 ulT (by decide+kernel)
theorem RUD:Qc 5133 2750=56533368161/\Sv 5133 2750=250390656904918:=
 ubt.O3 (by decide+kernel)
theorem RUC:Qc 5133 2749=56517351214/\Sv 5133 2749=250297018635332:=
 ubt.O3 (by decide+kernel)
theorem RUE:Qc 5134 2750=56557827670/\Sv 5134 2750=250535627561365:=
 ubt.O3 (by decide+kernel)
theorem Mqb:Qc 5132 2749=56492904722/\Sv 5132 2749=250152157140013:=
 ubt.O3 (by decide+kernel)
theorem RU5:Qc 6430 2750=92880699790/\Sv 6430 2750=489881631096565:=
 ubt.O3 (by decide+kernel)
theorem RU4:Qc 6428 2749=92790099194/\Sv 6428 2749=489246341901517:=
 ubt.O3 (by decide+kernel)
theorem RVC:Qc 6533 2750=96163810061/\Sv 6533 2750=513685424090718:=
 ubt.O3 (by decide+kernel)
theorem RVB:Qc 6530 2749=96038890535/\Sv 6530 2749=512792276262385:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAC2
namespace ProximityPrize.SubmissionBinaryLower.uAC2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def SI:UgZCore.SG:=
  ⟨5133,2750,1297,1400,1,15221,26221,28142691563,228812323,660123850,660239350,5936200000000000000,true,190938856284,3,
   ⟨true,817,11118012492,162,155,427930,8989692744,20105608084,0,0⟩,⟨true,817,11118012492,162,155,427930,8989692744,35717472049,0,0⟩,
   41868111,376195442460,3468036000,394469078519307000,4419786212825409223875,60352186580620418000,57556391992000,4769416036000,
   41841891,375855244478,3464254750,394112355477298241,4414582188091028758903,60270037329012264875,57478048276000,4762483745250,
   56533368161,250390656904918,56517351214,250297018635332,56492904722,250152157140013,56557827670,250535627561365,56492904722,250152157140013,92880699790,489881631096565,92790099194,489246341901517,96163810061,513685424090718,96038890535,512792276262385⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUD,RUC,Mqb,RUE,Mqb,RU5,RU4,RVC,RVB⟩
private theorem _aw:SI.checkAW 18843941325 2750 18838698450 2749 20599403847 (-2594) 206 (-2592)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-7988550707116100087034) 27620454155588308 64543055617304816 32267920699798990 (-30770834368453958) 2952227316828 (-2496032289151500)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-7989197004522631482238) 27620452607438341 64543415223956938 32268282115491520 (-30769064535803990) 3313080677364 (-2496160466577250)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-7989711485522413246363) 27620324430012591 64543778140769438 32268645032304020 (-30769093356491490) 3675717677364 (-2495903971819500)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-15977101402131206706024) 55240908269334725 129086111136834662 64535841350715994 (-61541668690293728) 5904454629252 (-4992064574521750)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-15978393996944269496432) 55240905173034791 129086830350138906 64536564182101054 (-61538129024993792) 6626161350324 (-4992320929373250)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-15979422958943833024682) 55240648818183291 129087556183763906 64537290015726054 (-61538186666368792) 7351435350324 (-4991807939857750)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:289270*1000000<=1000000*t+2336795*n₀+1168273*LG-1114047*Lc-90374*MW+119*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . apply UgZCore.AVz _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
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
local notation "ι" => KT
local notation "δ" => Ou
local notation "d" => Mb
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):ι p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem plus {a b:E} (bn:b≠0) (h:d a<d b):
  a+b≠0/\ d (a+b)=d b:=by
 by_cases az:a=0
 .simpa only[az,zero_add] using And.intro bn (rfl:d b=d b)
 exact usV az bn h
private theorem K5 (a b:E) (l:ℤ) (az:0<=l) (ha:d a<=l) (hb:d b<=l):d (a+b)<=l:=by
 by_cases h:a+b=0
 .rw[h,show d (0:E)=0 by simp[Mb]]
  exact az
 exact (ukm h).trans (max_le ha hb)
private theorem K2 (a b:E) (l:ℤ) (z:0<=l) (ha:d a+d b<=l):d (a*b)<=l:=by
 by_cases h:a=0
 .rw[h,zero_mul,show d (0:E)=0 by simp[Mb]]
  exact z
 by_cases u:b=0
 .rw[u,mul_zero,show d (0:E)=0 by simp[Mb]]
  exact z
 rwa[uc8 h u]
private theorem trunc (lam:E) (eq:lam=ι (C (LY.coeff 1))):
  ∃ L:E,L≠0/\ d L=1048576/\ d (δ L)<=0/\ ι LY=L^2+lam*ι X:=by
 obtain ⟨AF5,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=FDW
 have he:LY.coeff 1=AF5:=C_injective (ue4.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι LY=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,<-map_pow KT (C μ),<-C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι LY)=2097152:=by rw[AAJ,udu];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,uc8 (nz _ (C_ne_zero.mpr ue4.2.1)) (nz _ X_ne_zero),
    AAJ,AAJ,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι LY) by omega)
 have lr:lam*ι X+ι LY=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[udA ln] at ep
 refine ⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[ufR,uhJ,ugO,
  ufU,ufU,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,AAJ,natDegree_C]
 simp
private theorem L5 (A B XP V M R:E) (a t k:ℤ)
  (an:A≠0) (bn:B≠0) (mn:M≠0) (rn:R≠0) (ad:d A=a) (md:d M=2097152)
  (bc:d B<=2097150+t) (cc:d XP<=4194300+t) (rd:k=a+2*d R)
  (ac:0<=a) (ah:a<=80000) (th:t<=275000) (kl: -51000<=k) (kh:k<=25000)
  (form:XP=A*V^4+B*V^2+A*M^3*R^4):
  V≠0/\ 4*d V=6291456+2*k-2*a:=by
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
 have middle:d (B*V^2)<=2097150+t+2*d V:=by
  rw[uc8 bn (pow_ne_zero 2 vn),udA vn]
  omega
 refine ⟨vn,?_⟩
 rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 .have lo:=K5 (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus nn (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[form] at cc
  omega
 .exact h
 .have lo:=K5 (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero an (pow_ne_zero 4 vn))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[form,add_assoc,add_comm (A*V^4)] at cc
  omega
private theorem first (A P V H XP:E) (a t k:ℤ)
  (an:A≠0) (pn:P≠0) (vn:V≠0)
  (ad:d A=a) (pd:d P=2097152+k) (vd:1507000<=d V)
  (cc:d XP<=4194300+t) (h0:d H<=5242874+t)
  (th:t<=275000) (tl:190000<=t) (ah:a<=80000) (kl: -51000<=k) (al:0<=a)
  (wr:P^2*V=A*H+XP*δ (A*V)):
  δ (A*V)≠0/\ 4+2*k+d V-t<=d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[uc8 (pow_ne_zero 2 pn) vn,udA pn];omega
 have low:=K2 A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=K2 XP (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=ukm (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[<-wr] at e
 refine ⟨nn,?_⟩
 omega
private theorem L7 (U Q M W L g lam:E) (a k:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1507000<=d U) (qd:0<=d Q) (qh:d Q<=180000)
  (LP: -51000<=a+k) (dd:1048576+a+k<d (δ U)) (dh:d (δ U)<=1324000)
  (wd:d W=a+k) (ah:a<=80000) (kh:k<=25000)
  (ld:d L=1048576) (sd:d (δ L)<=0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)<=(2097152+k+a))
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0->0<=d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0/\ 1048576+d (δ U)<=d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0/\ d (δ U)<=d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=uc8 qn du
  by_cases q0:δ Q=0
  .rw[q0,zero_mul,zero_add]
   exact ⟨qq,by omega⟩
  have positive:=pq q0
  have he:=uc8 q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact ⟨v.1,by omega⟩
 have lo:=K2 lam W 105000 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=uc8 ln e.1
 have LL:=K2 (δ L) (M*W+Q*U) (2097152+k+a) (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[ufR,ugO,gd,uhJ,zero_mul,mul_zero,zero_add,zero_add,
  ugO,ufR,ugO,md,flat,mul_zero,add_zero,
  ugO]
 exact ⟨v.1,by omega⟩
private theorem last (U Q M W L g lam A XP:E) (a t k v:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1507000<=d U) (qd:0<=d Q) (qh:d Q<=180000)
  (dd:4+2*k+v-t<=d (δ U)) (dh:d (δ U)<=1324000)
  (wd:d W=a+k) (ah:a<=80000) (kh:k<=25000) (kl: -51000<=k)
  (ld:d L=1048576) (sd:d (δ L)<=0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0->0<=d (δ Q))
  (ad:d A=a) (ac:0<=a) (an:A≠0) (cc:d XP<=4194300+t)
  (th:t<=275000) (tl:190000<=t) (vd:1507000<=v) (ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*XP+lam*ι X*(M*W+Q*U)^2):
  1048576<=3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=L7 U Q M W L g lam a k un qn ln du ud qd qh (by omega)
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,uhJ]
  simp
 have LI:=ujh B dn
 have l:=K2 lam (A^3) (3*a) (by omega) (by rw[udA an];omega)
 have ll:=K2 (lam*A^3) XP (3*a+4194300+t) (by omega) (by omega)
 have lx:=K2 lam (ι X) 1 (by omega)
  (by rw[AAJ,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)<=2*(2097152+k+a):=by
  rw[pow_two]
  exact K2 _ _ _ (by omega) (by omega)
 have rr:=K2 (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=K5 _ _ (3*a+4194300+t) (by omega) ll rr
 rw[<-sq,udA bn] at res
 change 1048576+d (δ U)<=d (δ B) at dh'
 omega
private theorem IlE (A B XP V M R Q W L g lam:E)
  (ff:M=L^2+lam*ι X) (gl:g^2=lam) (form:XP=A*V^4+B*V^2+A*M^3*R^4)
  (w:W^2=A^4*lam*R^4) (q:Q^2*M=lam*(A*B)):
  (g*(A*V)^2+L*(M*W+Q*(A*V)))^2=
    lam*A^3*XP+lam*ι X*(M*W+Q*(A*V))^2:=by
 have l:L^2=M+lam*ι X:=by rw[ff,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aux:M*(M*W+Q*(A*V))^2=lam*A^3*(B*V^2+A*M^3*R^4):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,w]
  linear_combination (A*V)^2*q
 rw[add_pow_char _ _ 2,mul_pow,gl,mul_pow L,l,add_mul,aux,form]
 ring
theorem bound {D:Mt} {s:Ra D} {p q r:K[X]}
  (data:CcS s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.Mg:ℤ)-5242874=t) (kd:d data.AUp=k)
  (ah:a<=80000) (tl:190000<=t) (th:t<=275000) (kl: -51000<=k) (kh:k<=25000):
  1048576<=3*t+4*a-5*k:=by
 let A:=ι (D.gj 2)
 let B:=ι (D.gj 1)
 let XP:=ι (D.gj 0)
 let M:=ι LY
 let P:=ι p
 let Q:=ι q
 let V:=iV s
 let U:=A*V
 let W:=A*data.AUp
 let lam:=ι (C (LY.coeff 1))
 have ac:0<=a:=by omega
 have an:A≠0:=nz _ D.ucc
 have mn:M≠0:=nz _ (fun h=>by have e:=udu;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[AAJ,udu];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[ufU,ue4.1]
 have ld:d lam=0:=by dsimp only[lam];rw[AAJ,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[AAJ,ad]
 have bc:d B<=2097150+t:=by
  dsimp only[B];rw[AAJ]
  have f:=D.uh3 1
  change (D.gj 1).natDegree<=D.Mg+1-3145725 at f
  omega
 have cc:d XP<=4194300+t:=by
  dsimp only[XP];rw[AAJ]
  have f:=D.uh3 0
  change (D.gj 0).natDegree<=D.Mg+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0<=d Q:=by dsimp only[Q];rw[AAJ];positivity
 have qh:d Q<=180000:=by
  have h:=data.q_degree bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[AAJ] at bc ⊢
  omega
 obtain ⟨γ,hγ,kform⟩:=data.Fle
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>ue4.2.1 (by rw[<-hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[<-map_pow,<-C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.AUp=A*(G*data.R)^2 at kform
  rw[<-kd,kform,uc8 an (pow_ne_zero _ (mul_ne_zero gn data.A3X)),
    udA (mul_ne_zero gn data.A3X),uc8 gn data.A3X,Ad,
    show d G=0 by dsimp only[G];rw[AAJ,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=L5 A B XP V M data.R a t k an (nz _ bn) mn data.A3X Ad md
   bc cc rd ac ah th kl kh data.Uu
 have vd:1507000<=d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[uc8 an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[uc8 an data.B40,Ad,kd]
 have pEq:P=M*data.AUp+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.AUp^2:=by
   have e:=data.det
   rw[data.BIi] at e
   exact e
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.AUp+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=uc8 mn data.B40
 have low:=uc8 Qn vn
 have pp:=plus (mul_ne_zero mn data.B40) (show d (Q*V)<d (M*data.AUp) by omega)
 rw[add_comm,<-pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))<=5242874+t:=by
  rw[AAJ,ujX]
  have z:=D.ulA 0
  change 2*(D.Pj 0).natDegree<=D.Mg-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+XP*δ U:=by
  have h:=uy7 s 2 0
  rw[<-p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[us8 s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ XP a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)<=1324000:=by
  dsimp only[U,A]
  rw[us8 s 2,AAJ,ujX]
  have z:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.Mg-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,uc8 pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.AUp=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,uhJ]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.Hag
  unfold udN at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain ⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0->0<=d (δ Q):=by
  intro _
  dsimp only[Q];rw[ufU,AAJ];positivity
 apply last U Q M W L (G^2) lam A XP a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (uhJ _) pq Ad ac an cc th tl vd ve
 apply IlE A B XP V M data.R Q W L _ lam ff (by rw[<-pow_mul];exact ge) data.Uu _ prod
 rw[ws,<-ge]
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
def M2d (t n m v z ZJ:ℤ):Prop:=
 ∀ Af5 f₁:ℤ,0<=z->0<=Af5->Af5=ZJ->Af5<=289413->0<=f₁->(241132<=f₁\/Af5-z<=f₁)->
 2730*z+2158*(n+m+Af5)+972*v<=1017832990+14*f₁/\
 1076029767918+761999*z<=4000000*t+7374062*n+3669377*m-3862504*v+7115*f₁-33241*Af5
structure OLo (t n m v z ZJ:ℤ) where
  k:ℤ
  a:ℤ
  Bvh:0<=a
  res:10*k-2*a<=8*t-2097176
  lower:ZJ-n<=k
  finite:3*a<=10*k+9*(n+m)+4*n-27*v
  AE6:3*a<=11*k+6*(n+m)+8*n-27*v
  joint:3*a+2*z<=11*k+8*(n+m)+8*n-27*v
  den:z<=k+2*n
  AFX:1000*t+1200*(n+m)<=297500000+1090*v+68*z
  AAk:1000*t+1278*(2*n+m)<=317876000+1210*v
  degree:a<=80000->190000<=t→t<=275000-> -51000<=k->k<=25000->1048576<=3*t+4*a-5*k
def Jh1 (D:Mt):Prop:=
  M2d ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.Px (D.gj 2)).natDegree (ujU D).card/\
  Nonempty (OLo ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3
   (uby.Px (D.gj 2)).natDegree (ujU D).card)
private theorem L9 {D:Mt} {s:Ra D} {p q r:K[X]}
  (data:CcS s p q r):
  10*Mb data.AUp-2*((D.gj 2).natDegree:ℤ)<=8*((D.Mg:ℤ)-5242874)-2097176:=by
 have nz (P:K[X]) (pn:P≠0):KT P≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
 have mn:LY≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
 have a:=nz _ D.ucc
 have rr:=nz _ D.CLi
 have lam:=nz _ (C_ne_zero.mpr ue4.2.1)
 have e:=congrArg Mb data.Iax
 rw[uc8 (mul_ne_zero rr a) lam,uc8 rr a,
  uc8 (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.B40),
  udA (nz _ mn),udA data.B40,
  AAJ,AAJ,AAJ,
  AAJ,natDegree_C,udu] at e
 have lo:=D.ARc
 have hi:=D.G3F
 change 5242875<=D.Mg+1 at lo
 change D.APd.natDegree<=8*D.Mg-20971500+4+(D.gj 2).natDegree at hi
 clear * - e hi lo;omega
private theorem L8 (k a t n m v z ZJ:ℤ) (ht:0<=t) (hn:0<=n) (hm:0<=m) (hv:0<=v)
  (Bvh:0<=a) (resultant:10*k-2*a<=8*t-2097176) (lower:ZJ-n<=k)
  (finite:3*a<=10*k+9*(n+m)+4*n-27*v)
  (K3:3*a<=11*k+6*(n+m)+8*n-27*v) (K4:3*a+2*z<=11*k+8*(n+m)+8*n-27*v) (den:z<=k+2*n)
  (short:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (hc:1000*t+1200*(n+m)<=297500000+1090*v+68*z)
  (degree:a<=80000->190000<=t→t<=275000-> -51000<=k->k<=25000->1048576<=3*t+4*a-5*k):
  M2d t n m v z ZJ:=by
 intro Af5 f₁ sz nn eq high nf O7
 subst Af5
 rcases O7 with MO|MO<;>constructor
 all_goals
  first
  | linarith
  | (by_contra! KG
     have hi:a<=80000:=by linarith
     have lo:190000<=t:=by linarith
     have th:t<=275000:=by linarith
     have kl: -51000<=k:=by linarith
     have kh:k<=25000:=by linarith
     have h:=degree hi lo th kl kh
     linarith)
theorem Sf0 {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (low:A0F d)
  (Axq:ujF.Geometry f)
  (s:Ra d.D) (p0:s.P0=0) (bn:d.D.gj 1≠0)
  (flat:Ou (udN d.D)=0) (AFX:upf d.D):
  Jh1 d.D:=by
 obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩:=
  SPY d low Axq s p0 bn flat AFX
 have lower:=data.uDIL bn qn p2 q2 r2 low.Ajd d.DO4
 have K3:=data.uCDU bn qn p2 q2 r2 low.Ajd d.DO4
 rw[Nat.cast_add] at K3
 have K4:=data.uCDT bn qn p2 q2 r2 low.Ajd d.DO4
 rw[Nat.cast_add] at K4
 have zle:=data.uCcB bn qn p2 q2 r2 low.Ajd d.DO4
 rw[Nat.cast_add] at finite
 have BPj:=d.D.ARc
 norm_num[wY] at BPj
 have AET:=ueQ d (d.orders ▸ low.Ajd)
 let t:ℤ:=(d.D.Mg:ℤ)-5242874
 let a:ℤ:=(d.D.gj 2).natDegree
 let k:=Mb data.AUp
 let n:ℤ:=d.D.n0
 let m:ℤ:=d.D.n1
 let v:ℤ:=d.D.n3
 let z:ℤ:=(uby.Px (d.D.gj 2)).natDegree
 let ZJ:ℤ:=(ujU d.D).card
 have Bvh:0<=a:=Int.natCast_nonneg _
 have res:10*k-2*a<=8*t-2097176:=L9 data
 have K6:1000*t+1177*(n+m)<=292500000+1094*v+83*z:=by
  unfold upf at AFX
  unfold t n m v z
  clear * - BPj AFX
  omega
 have sh:1000*t+1300*(2*n+m)<=318958000+1197*v:=by
  unfold t n m v
  rw[d.weight,AET.1,AET.2.1,AET.2.2.2]
  have h:=Axq.Ac6
  clear * - h
  omega
 have Ctt:1000*t+1278*(2*n+m)<=317876000+1210*v:=by
  unfold t n m v
  rw[d.weight,AET.1,AET.2.1,AET.2.2.2]
  have h:=Axq.AAk
  clear * - h
  omega
 have hc:1000*t+1200*(n+m)<=297500000+1090*v+68*z:=by
  have K8:3*a<=11*k+6*(n+m)+8*n-27*v:=K3
  have K7:z<=k+2*n:=zle
  have Kj:0<=n:=Int.natCast_nonneg _
  have K9:0<=m:=Int.natCast_nonneg _
  linarith only[K6,res,K8,K7,sh,Kj,K9]
 have degree:=uAog.bound data bn qn p2 r2 a t k rfl rfl rfl
 refine ⟨L8 k a t n m v z ZJ (by unfold t;omega) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) Bvh res lower finite K3 K4 zle sh hc degree,?_⟩
 exact ⟨⟨k,a,Bvh,res,lower,finite,K3,K4,zle,hc,Ctt,degree⟩⟩
end ProximityPrize.SubmissionBinaryLower.uxZ
end UnitPureBudget65
end ProofsPureBudget65
