import ProximityPrize.SubmissionBinaryLower.SP83
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Swift78x86407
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
private theorem ufcAux0:affineMoments 1048575 2183 18959 2184 = ![2386020,3472454440,0,3641127178195780,5962345754295589750,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 2183 18959 18960 = ![39016416,390710689948,0,409689420003075148,5199319182557287665010,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux3:affineMoments 1048575 2183 18959 21142 = ![41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020]:=udB_t ufcAux1 (by decide+kernel)
theorem ufc:affineMoments 1048575 2183 18959 21143 = ![41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020]:=udB_s ufcAux3 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 2182 18955 2183 = ![2383836,3467686768,0,3636127918912216,5951432371279569538,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 2182 18955 18955 = ![38988726,390326470926,0,409286537590601202,5192828626842003438928,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 2182 18955 18956 = ![38990908,390367830736,0,409329906450992481,5193650683590720132373,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
theorem ufa:affineMoments 1048575 2182 18955 21138 = ![41371470,437224035458,1732652012,458462147854439078,6161372655635865153850,36420336242814775342,34733175097712,1890756210252]:=udB_t ufaAux2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨6439,2183,0,2470,646,18959,27691,29602920195,570511088,328728901,328820587,1000000000000000000000,false,0,2,⟨true,2070,11767601827,161,73,427853,21385084010,33150588685,0,0⟩,⟨true,2070,11767601827,161,73,427853,21385084010,55609740404,0,0⟩,41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020,41371470,437224035458,1732652012,458462147854439078,6161372655635865153850,36420336242814775342,34733175097712,1890756210252,76927867240,389573617872250,76898074764,389393895303462,76872350182,389212944980879,94465476209,518666233922746,94371272422,517989285930914,76927867240,389573617872250,76846629965,389032050862036,153820709825,1030282816926330,153648892028,1028770648447063⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-4173796771699339653128) 13599560476333132 33822060374430554 16909595341783612 (-14586266635295492) 831866947587122 (-783229909388836)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4173587512056411363384) 13599558945588742 33822056567515428 16909593438487554 (-14584388125401554) 829359946090056 (-783294017513280)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4173443888976775219640) 13599494837464298 33822056567515428 16909593438487554 (-14584823643349874) 829246041395880 (-783165713102864)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-8347593530703554639584) 27199120911294794 67644120645971510 33819190632126790 (-29172533226218540) 1663733892641924 (-1566459816394928)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-8347175011417698060096) 27199117849806014 67644113032141258 33819186825534674 (-29168776206430664) 1658719889647792 (-1566588032643816)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-8346887765258425772608) 27198989633557126 67644113032141258 33819186825534674 (-29169647242327304) 1658492080259440 (-1566331423822984)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (bad : ¬ (0<(-1432385774)+2183*t+4940*n₃+1292*E\/0<(-382773088)+1292*E\/0<=3069217877999-10000000*t-24870083*n₀-12433986*n₁+10724534*n₃-609762*E+575879*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain⟨_,_,row⟩:=bad
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98754)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (bad : ¬ (0<(-1432385774)+2183*((f.WF:ℤ)-5242874)+4940*(count f.k 3:ℤ)+1292*(exceptionalCount f:ℤ)\/0<(-382773088)+1292*(exceptionalCount f:ℤ)\/0<=3069217877999-10000000*((f.WF:ℤ)-5242874)-24870083*(count f.k 0:ℤ)-12433986*(count f.k 1:ℤ)+10724534*(count f.k 3:ℤ)-609762*(exceptionalCount f:ℤ)+575879*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain⟨hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 29602922551 570511087 5939900000000000000 ⟨true,1755,10951351989,173,84,427842,18060153721,(if q=1 then 29009408558 else 48989845294),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((6439:ℤ)*1476501+2470*(count f.k 3:ℤ)+646*(exceptionalCount f:ℤ))-1+2183*((f.WF:ℤ)-1048574)<=(29602922551:ℤ)
   omega
 . right;change 2*(646:ℤ)*(exceptionalCount f:ℤ)+2183*86000<=(570511087:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x86407
