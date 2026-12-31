import ProximityPrize.SubmissionBinaryLower.Lift80
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.udR
def all8(p:Fin 8->Bool):Bool:=p 0&&p 1&&p 2&&p 3&&p 4&&p 5&&p 6&&p 7
private lemma all8_true{p:Fin 8->Bool}(h:all8 p=true)(i:Fin 8):p i=true:=by
 unfold all8 at h;simp only[Bool.and_eq_true] at h
 fin_cases i<;>simp_all
def chkUel(w s J n:ℕ)(v:Fin 8->ℕ):Bool:=
 Nat.ble 1 w&&Nat.ble n (s+1)&&Nat.ble n (J+1)&&all8 fun i=>earlyNumerator w n i==24*(v i:ℤ)
lemma uel'{w s J n:ℕ}{v:Fin 8->ℕ}(h:chkUel w s J n v=true):affineMoments w s J n=v:=by unfold chkUel at h;simp only[Bool.and_eq_true,Nat.ble_eq] at h;exact uel w s J n h.1.1.1 h.1.1.2 h.1.2 v (fun i=>beq_iff_eq.mp (all8_true h.2 i))
def chkStep(w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 (n==a+1)&&all8 fun i=>b i+ukP w s J a i==c i
lemma udB_s{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkStep w s J a n b c=true):affineMoments w s J n=c:=by unfold chkStep at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;funext i;rw[h.1,momentsNext,d,Pi.add_apply];exact beq_iff_eq.mp (all8_true h.2 i)
def chkMid(w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let n0:ℤ:=(s:ℤ)+1-(p:ℤ);let n1:ℤ:=(s:ℤ)+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble s a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+1)&&
 all8 fun i=>48*(b i:ℤ)+cubicTotal (fun j=>rowLine w a 0 n0 2 0 0 j i) k+
  cubicTotal (fun j=>rowLine w ((a:ℤ)+1) 0 n1 2 0 0 j i) k==48*(c i:ℤ)
lemma udB_m{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkMid w s J a n b c=true):affineMoments w s J n=c:=by
 unfold chkMid at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,han⟩,heven⟩,hnJ⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply udB w s J a ((n-a)/2) 0 ((s:ℤ)+1-(((a-s)%2:ℕ):ℤ)) 0 ((s:ℤ)+(((a-s)%2:ℕ):ℤ)) 0 0 hw b c d
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (all8_true hv i)
def chkTop(w s J a n:ℕ)(d e:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let b:ℤ:=(a:ℤ)-J;let c:ℤ:=b+1
 let n0:ℤ:=(J:ℤ)+s+1-a-(p:ℤ);let n1:ℤ:=(J:ℤ)+s-1-a+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble (s+1) a&&Nat.ble J a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+s+1)&&
 all8 fun i=>48*(d i:ℤ)+cubicTotal (fun j=>rowLine w a b n0 2 2 (-2) j i) k+
  cubicTotal (fun j=>rowLine w ((a:ℤ)+1) c n1 2 2 (-2) j i) k==48*(e i:ℤ)
lemma udB_t{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkTop w s J a n b c=true):affineMoments w s J n=c:=by
 unfold chkTop at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain⟨⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,hJa⟩,han⟩,heven⟩,hnJs⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply udB w s J a ((n-a)/2) ((a:ℤ)-J) ((J:ℤ)+s+1-a-(((a-s)%2:ℕ):ℤ)) ((a:ℤ)-J+1) ((J:ℤ)+s-1-a+(((a-s)%2:ℕ):ℤ)) 2 (-2) hw b c d
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (all8_true hv i)
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.ubt
section
open ubi ubw uf8 ucz unw urJ ueS uf4
def chkUbs(m s A B:ℕ):Bool:=fmR m s==A&&fmL m s==B
lemma ubs'{m s A B:ℕ}(h:chkUbs m s A B=true):
 rankKerD m s=A/\localMoment m s=B:=by unfold chkUbs at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;exact ubs m s A B h.1 h.2
end
end ProximityPrize.SubmissionBinaryLower.ubt
namespace ProximityPrize.SubmissionBinaryLower.Swift78x9001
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
private theorem ufcAux0:affineMoments 1048575 5031 24495 5032 = ![12663028,42471795912,0,44534842162527444,168052226900297309934,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 5031 24495 24496 = ![110596144,1488307358844,0,1560601621237676892,25792496776352735012586,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux3:affineMoments 1048575 5031 24495 29526 = ![123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340]:=udB_t ufcAux1 (by decide+kernel)
theorem ufc:affineMoments 1048575 5031 24495 29527 = ![123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340]:=udB_s ufcAux3 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 5030 24491 5031 = ![12657996,42446479920,0,44508296458874040,167918675465217034410,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 5030 24491 24491 = ![110551526,1487403934350,0,1559654313060054290,25771581816390039663960,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux2:affineMoments 1048575 5030 24491 24492 = ![110556556,1487527124080,0,1559783486718541105,25774745408460040250125,0,0,0]:=udB_s ufaAux1 (by decide+kernel)
theorem ufa:affineMoments 1048575 5030 24491 29522 = ![123207006,1818566207250,21216912220,1906902750932347350,34876865414386096267530,600822106065727271110,572989234059440,53365836879420]:=udB_t ufaAux2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨8413,5031,0,1322,2021,24495,44619,49319431231,1630165088,360763403,360974705,1000000000000000000000,false,0,2,⟨true,5926,21327242324,148,37,427889,61066305296,82391450468,0,0⟩,⟨true,5926,21327242324,148,37,427889,61066305296,134250890933,0,0⟩,123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340,123207006,1818566207250,21216912220,1906902750932347350,34876865414386096267530,600822106065727271110,572989234059440,53365836879420,270896219545,2024161047384322,270855105401,2023742821076468,270783115173,2023030789883987,436973341581,3837110959607444,436719666323,3834142153770027,270896219545,2024161047384322,270711135006,2022318927957770,374883017640,3121474263574210,374568719073,3117978339010627⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-12819053336589723195928) 44446759698966144 103875650324907814 51934195691162832 (-50670787416644880) (-5000490700818168) (-4565302818503620)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-12818390563505951060800) 44446755140306922 103875639671098584 51934190364630474 (-50666419782882870) (-5033659085298398) (-4566087844255760)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-12817173002525806212960) 44445970114554782 103875639671098584 51934190364630474 (-50667657843180310) (-5035551762954318) (-4564517324498720)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-25638106637650049366584) 88893519274725282 207751300361874838 103868391238365330 (-101341574692831696) (-10000981387792486) (-9130605624351760)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-25636781091482505096328) 88893510157406838 207751279054256378 103868380585300614 (-101332839425307676) (-10067318156752946) (-9132175675856040)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-25634345969522215400648) 88891940105902558 207751279054256378 103868380585300614 (-101335315545902556) (-10071103512064786) (-9129034636341960)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (bad : ¬ (0<=(-900385874)+5031*t+2644*n₃+4042*E\/0<=(-6037201)+4042*E\/0<=288436539959858-1000000000*t-2337121664*n₀-1168479172*n₁+1139983169*n₃+113296026*E+102698115*tau)):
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
  (bad : ¬ (0<=(-900385874)+5031*((f.WF:ℤ)-5242874)+2644*(count f.k 3:ℤ)+4042*(exceptionalCount f:ℤ)\/0<=(-6037201)+4042*(exceptionalCount f:ℤ)\/0<=288436539959858-1000000000*((f.WF:ℤ)-5242874)-2337121664*(count f.k 0:ℤ)-1168479172*(count f.k 1:ℤ)+1139983169*(count f.k 3:ℤ)+113296026*(exceptionalCount f:ℤ)+102698115*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain⟨hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 46845514999 438703200 5939999900000000000 ⟨true,1601,10823484753,277,103,427823,16449818793,(if q=1 then 27271206394 else 46318641318),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((8413:ℤ)*1476501+1322*(count f.k 3:ℤ)+2021*(exceptionalCount f:ℤ))-1+5031*((f.WF:ℤ)-1048574)<=(46845514999:ℤ)
   omega
 . right;change 2*(2021:ℤ)*(exceptionalCount f:ℤ)+5031*86000<=(438703200:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x9001
namespace ProximityPrize.SubmissionBinaryLower.Swift78x9002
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
private theorem ufcAux0:affineMoments 1048575 3280 27781 3281 = ![5384121,11773277920,0,12345159008325040,30372177450231679660,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 3280 27781 27781 = ![85756371,1259994512670,0,1321198608445906290,24573093125767593627160,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 3280 27781 27782 = ![85759651,1260085634350,0,1321294156356134730,24575747542261649918800,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
theorem ufc:affineMoments 1048575 3280 27781 31062 = ![91138851,1415409137270,5883947720,1484162486667955850,29281914677011965677380,181522050357613223860,173113096184240,9651144574920]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 3279 27777 3280 = ![5380840,11762516240,0,12333874585099880,30335164542053154860,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 3279 27777 27778 = ![85722031,1259340706808,0,1320513044060640071,24557650823850942004268,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 3279 27777 31056 = ![91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680]:=udB_t ufaAux1 (by decide+kernel)
theorem ufa:affineMoments 1048575 3279 27777 31057 = ![91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680]:=udB_s ufaAux3 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9555,3280,0,2702,63,27781,40901,43926088817,319409264,523741817,523879577,1000000000000000000000,false,0,2,⟨true,1166,11290190450,249,125,427801,11982300136,23270393434,0,0⟩,⟨true,1166,11290190450,249,125,427801,11982300136,40550769158,0,0⟩,91138851,1415409137270,5883947720,1484162486667955850,29281914677011965677380,181522050357613223860,173113096184240,9651144574920,91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680,254001848110,1912706283408380,253936503370,1912118807774540,253879209685,1911520041322250,257625574531,1950693386682878,257443821224,1948881080135580,254001848110,1912706283408380,253821922559,1910921400199332,432811309073,4032068398482052,432470859535,4027879421889950⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-14595688182064936957940) 47710391471119995 120019128561150270 60006129183353040 (-52386127604118772) 343189032740274 (-2817156663882680)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-14594871509734174744440) 47710388100495808 120019120082170256 60006124944105716 (-52381132772348448) 342858204025260 (-2817374170917920)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-14594461209947417271760) 47710170593460568 120019120082170256 60006124944105716 (-52382208332630048) 342833126194860 (-2816938957817040)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-29191376336265192166700) 95420782851142039 240038256893138918 120012258252131828 (-104772255108213170) 686378064825096 (-5634313322386160)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-29189742991603667739700) 95420776109893665 240038239935178890 120012249773637180 (-104762265444672522) 685716407395068 (-5634748336456640)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-29188922392030152794340) 95420341095823185 240038239935178890 120012249773637180 (-104764416565235722) 685666251734268 (-5633877910254880)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (bad : ¬ (0<=(-1155390593)+3280*t+5404*n₃+126*E\/0<=(-20061409)+126*E\/0<=305935162508885-1000000000*t-2515587737*n₀-1257721869*n₁+1097925405*n₃-7185745*E+59042735*tau)):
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
  (bad : ¬ (0<=(-1155390593)+3280*((f.WF:ℤ)-5242874)+5404*(count f.k 3:ℤ)+126*(exceptionalCount f:ℤ)\/0<=(-20061409)+126*(exceptionalCount f:ℤ)\/0<=305935162508885-1000000000*((f.WF:ℤ)-5242874)-2515587737*(count f.k 0:ℤ)-1257721869*(count f.k 1:ℤ)+1097925405*(count f.k 3:ℤ)-7185745*(exceptionalCount f:ℤ)+59042735*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain⟨hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 43128628702 302141408 5939999900000000000 ⟨true,1103,10867012326,254,131,427795,11335659699,(if q=1 then 22200574873 else 38734450734),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9555:ℤ)*1476501+2702*(count f.k 3:ℤ)+63*(exceptionalCount f:ℤ))-1+3280*((f.WF:ℤ)-1048574)<=(43128628702:ℤ)
   omega
 . right;change 2*(63:ℤ)*(exceptionalCount f:ℤ)+3280*86000<=(302141408:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x9002
