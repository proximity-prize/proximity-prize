import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.E8Pay78x0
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 700 27975 701 = ![246051,114823800,0,120401308673100,63240787380545775,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 700 27975 27975 = ![19351488,274039033606,0,287350472923869550,5360085243680800522825,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 700 27975 27976 = ![19352188,274058616106,0,287371006643562400,5360659674489208001575,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 700 27975 28676 = ![19597188,280969780156,57289050,294617880372957700,5565092517617960173600,1701550548918654525,1622726632800,20065459050]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 699 27971 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 699 27971 27972 = ![19322114,273589290240,0,286878883293678214,5350711719228623902315,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 699 27971 28670 = ![19566414,280479649590,57044050,294103941735260664,5554497833498549270790,1694004600422659525,1615530248500,19951125950]:= udB_t ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 699 27971 28671 = ![19566414,280479649590,57044050,294103941735260664,5554497833498549270790,1694004600422659525,1615530248500,19951125950]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨9605,700,329,281,1336,27975,30775,32376002663,831618864,184482532,184511932,1000000000000000000000,true,78767100720,2,⟨true,3174,11021560026,188,58,428027,32615657158,43635120032,0,0⟩,⟨true,3174,11021560026,188,58,428027,32615657158,70963521813,0,0⟩,19597188,280969780156,57289050,294617880372957700,5565092517617960173600,1701550548918654525,1622726632800,20065459050,19566414,280479649590,57044050,294103941735260664,5554497833498549270790,1694004600422659525,1615530248500,19951125950,62332653615,413829956762565,62246866835,413239147043485,62233674090,413110094057255,81234145811,611641465606885,81091721220,610433394053065,66755209795,457826701530065,66635920022,456897020336463,66100525291,451222378555265,65968704564,450168127466057⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 30067888125 700 30062645250 699 29746564615 (-658) (-96) 2014 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1639103035859194885712) 3609381038965002 9734295663164760 4866891871418500 (-4059330242877924) 1998397448176144 (-45191309420950) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1639121133904292846862) 3609380315007684 9734299786724554 4866896971241424 (-4059194671297360) 1992022971308240 (-45193420050800) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1639122652182438630912) 3609378204377834 9734305751494554 4866902936011424 (-4059193801057360) 1992004714398240 (-45189189726100) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3278206062840179099426) 7218762058363590 19468591273561338 9733783716454308 (-8118660463751124) 3996794885511984 (-90382618596900) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3278242258930375021726) 7218760610448954 19468599520680926 9733793916100156 (-8118389320589996) 3984045931776176 (-90386839856600) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3278245295486666589826) 7218756389189254 19468611450220926 9733805845640156 (-8118387580109996) 3984009417956176 (-90378379207200) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0 <= 321323510 + 700*t + 658*(n₀+n₁) + 2110*n₃ - 2014*(E+n₃) \/
   0 <= (-1073354064) + 700*t - 2110*n₃ + 2672*(E+n₃) \/
   0 <= (-1023525965) + 700*t + 2800*(n₀+n₁) - 4072*n₃ + 2672*(E+n₃) \/
   0 <= 459886567588876 - 1000000000*t - 1365497417*(n₀+n₁) + 1699608650*n₃ - 558894241*(E+n₃))):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0 <= 321323510 + 700*((f.WF:ℤ)-5242874) + 658*((count f.k 0:ℤ)+count f.k 1) + 2110*(count f.k 3:ℤ) - 2014*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= (-1073354064) + 700*((f.WF:ℤ)-5242874) - 2110*(count f.k 3:ℤ) + 2672*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= (-1023525965) + 700*((f.WF:ℤ)-5242874) + 2800*((count f.k 0:ℤ)+count f.k 1) - 4072*(count f.k 3:ℤ) + 2672*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= 459886567588876 - 1000000000*((f.WF:ℤ)-5242874) - 1365497417*((count f.k 0:ℤ)+count f.k 1) + 1699608650*(count f.k 3:ℤ) - 558894241*((exceptionalCount f:ℤ)+count f.k 3)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 32376002663 858549964 5936200000000000000 ⟨true,3129,10791944192,192,59,428026,32159763089,(if q=1 then 42949610129 else 69820449041),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((9605:ℤ)*1476660+281*(count f.k 3:ℤ)+1336*(exceptionalCount f:ℤ))-1+700*((f.WF:ℤ)-1048574) <= (32376002663:ℤ)
   omega
 . change 2*(1336:ℤ)*(exceptionalCount f:ℤ)+700*((f.WF:ℤ)-5242874+4*((count f.k 0:ℤ)+count f.k 1)-2*(count f.k 3:ℤ)-235680) <= (858549964:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.E8Pay78x0
