import ProximityPrize.SubmissionBinaryLower.Lift80
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.LG
def cDE(p:Fin 8->Bool):Bool:=p 0&&p 1&&p 2&&p 3&&p 4&&p 5&&p 6&&p 7
private lemma dyx{p:Fin 8->Bool}(h:cDE p=true)(i:Fin 8):p i=true:=by
 unfold cDE at h;simp only[Bool.and_eq_true] at h
 fin_cases i<;>simp_all
def f8T(w s J n:ℕ)(v:Fin 8->ℕ):Bool:=
 Nat.ble 1 w&&Nat.ble n (s+1)&&Nat.ble n (J+1)&&cDE fun i=>cba w n i==24*(v i:ℤ)
lemma awh{w s J n:ℕ}{v:Fin 8->ℕ}(h:f8T w s J n v=true):oN w s J n=v:=by unfold f8T at h;simp only[Bool.and_eq_true,Nat.ble_eq] at h;exact Uz w s J n h.1.1.1 h.1.1.2 h.1.2 v (fun i=>beq_iff_eq.mp (dyx h.2 i))
def f1E(w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 (n==a+1)&&cDE fun i=>b i+ukP w s J a i==c i
lemma avY{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:oN w s J a=b)(h:f1E w s J a n b c=true):oN w s J n=c:=by unfold f1E at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;funext i;rw[h.1,Xp,d,Pi.add_apply];exact beq_iff_eq.mp (dyx h.2 i)
def f8Q(w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let d:ℤ:=(s:ℤ)+1-(p:ℤ);let e:ℤ:=(s:ℤ)+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble s a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+1)&&
 cDE fun i=>48*(b i:ℤ)+bsg (fun j=>a9c w a 0 d 2 0 0 j i) k+
  bsg (fun j=>a9c w ((a:ℤ)+1) 0 e 2 0 0 j i) k==48*(c i:ℤ)
lemma avX{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:oN w s J a=b)(h:f8Q w s J a n b c=true):oN w s J n=c:=by
 unfold f8Q at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,han⟩,heven⟩,hnJ⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply Iq w s J a ((n-a)/2) 0 ((s:ℤ)+1-(((a-s)%2:ℕ):ℤ)) 0 ((s:ℤ)+(((a-s)%2:ℕ):ℤ)) 0 0 hw b c d
 .intro j f;constructor<;>simp only[sL,KW.qJ,BE.jS]<;>(try split_ifs)<;>omega
 .intro j f;constructor<;>simp only[sL,KW.qJ,BE.jS]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (dyx hv i)
def f8R(w s J a n:ℕ)(d e:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let b:ℤ:=(a:ℤ)-J;let c:ℤ:=b+1
 let f:ℤ:=(J:ℤ)+s+1-a-(p:ℤ);let g:ℤ:=(J:ℤ)+s-1-a+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble (s+1) a&&Nat.ble J a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+s+1)&&
 cDE fun i=>48*(d i:ℤ)+bsg (fun j=>a9c w a b f 2 2 (-2) j i) k+
  bsg (fun j=>a9c w ((a:ℤ)+1) c g 2 2 (-2) j i) k==48*(e i:ℤ)
lemma avZ{w s J a n:ℕ}{b c:Fin 8->ℕ}(d:oN w s J a=b)(h:f8R w s J a n b c=true):oN w s J n=c:=by
 unfold f8R at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain⟨⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,hJa⟩,han⟩,heven⟩,hnJs⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply Iq w s J a ((n-a)/2) ((a:ℤ)-J) ((J:ℤ)+s+1-a-(((a-s)%2:ℕ):ℤ)) ((a:ℤ)-J+1) ((J:ℤ)+s-1-a+(((a-s)%2:ℕ):ℤ)) 2 (-2) hw b c d
 .intro j f;constructor<;>simp only[sL,KW.qJ,BE.jS]<;>(try split_ifs)<;>omega
 .intro j f;constructor<;>simp only[sL,KW.qJ,BE.jS]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (dyx hv i)
end ProximityPrize.SubmissionBinaryLower.LG
namespace ProximityPrize.SubmissionBinaryLower.lK
section
open ubi ubw uf8 ucz unw urJ Sf uf4
def f8S(m s A B:ℕ):Bool:=fmR m s==A&&fmL m s==B
lemma aa4{m s A B:ℕ}(h:f8S m s A B=true):
 rankKerD m s=A/\tH m s=B:=by unfold f8S at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;exact oO m s A B h.1 h.2
end
end ProximityPrize.SubmissionBinaryLower.lK
namespace ProximityPrize.SubmissionBinaryLower.enR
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma aDQ:oN 1048575 5031 24495 5032 = ![12663028,42471795912,0,44534842162527444,168052226900297309934,0,0,0]:=awh (by decide+kernel)
private lemma aDR:oN 1048575 5031 24495 24496 = ![110596144,1488307358844,0,1560601621237676892,25792496776352735012586,0,0,0]:=avX aDQ (by decide+kernel)
private lemma bPX:oN 1048575 5031 24495 29526 = ![123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340]:=avZ aDR (by decide+kernel)
lemma Vi:oN 1048575 5031 24495 29527 = ![123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340]:=avY bPX (by decide+kernel)
private lemma aDO:oN 1048575 5030 24491 5031 = ![12657996,42446479920,0,44508296458874040,167918675465217034410,0,0,0]:=awh (by decide+kernel)
private lemma aDP:oN 1048575 5030 24491 24491 = ![110551526,1487403934350,0,1559654313060054290,25771581816390039663960,0,0,0]:=avX aDO (by decide+kernel)
private lemma aWZ:oN 1048575 5030 24491 24492 = ![110556556,1487527124080,0,1559783486718541105,25774745408460040250125,0,0,0]:=avY aDP (by decide+kernel)
lemma VA:oN 1048575 5030 24491 29522 = ![123207006,1818566207250,21216912220,1906902750932347350,34876865414386096267530,600822106065727271110,572989234059440,53365836879420]:=avZ aWZ (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨8413,5031,0,1322,2021,24495,44619,49341980079,1643806837,360710904,360922206,1000000000000000000000,false,0,2,⟨true,5032,121456719400,26,25,427821,51895751064,173350373312,0,0⟩,⟨true,5032,121456719400,26,25,427821,51895751064,320754013779,0,0⟩,123251624,1819532909144,21229567700,1907916410197019472,34901253190363956643656,601280658452125133970,573426544170840,53408283359340,123207006,1818566207250,21216912220,1906902750932347350,34876865414386096267530,600822106065727271110,572989234059440,53365836879420,270896219545,2024161047384322,270855105401,2023742821076468,270783115173,2023030789883987,436973341581,3837110959607444,436719666323,3834142153770027,270896219545,2024161047384322,270711135006,2022318927957770,374883017640,3121474263574210,374568719073,3117978339010627⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-12838851686353978231280) 44440291454358150 103860533721373604 51926637917588166 (-50663413508742944) (-4999763912537018) (-4564638418459100)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-12838195049590211645912) 44440286895698928 103860523067564374 51926632591055808 (-50659045874980934) (-5032932297017248) (-4565423444211240)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-12836976858304391617272) 44439501869946788 103860523067564374 51926632591055808 (-50660283935278374) (-5034824974673168) (-4563852924454200)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-25677703337118500039848) 88880582785509294 207721067154806418 103853275691215998 (-101326826877027824) (-9999527811230186) (-9129276824262720)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-25676390063590966869112) 88880573668190850 207721045847187958 103853265038151282 (-101318091609503804) (-10065864580190646) (-9130846875767000)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-25673953681019326811832) 88879003616686570 207721045847187958 103853265038151282 (-101320567730098684) (-10069649935502486) (-9127705836252920)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(g:0<=E)(k:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(f:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(h:tau<=t)
  (l: ¬ (0<=(-900385874)+5031*t+2644*n₃+4042*E\/0<=(-6037201)+4042*E\/0<=288913282089961-1000000000*t-2337121664*n₀-1168479172*n₁+1139983169*n₃+113296026*E+102698115*tau)):
  MC q t n₀ n₁ n₃ E tau:=by
 push Not at l
 obtain⟨_,_,row⟩:=l
 refine⟨?_,?_,?_⟩
 . rcases m with rfl | rfl
   . rw[sN.CI acz];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acC];linarith only[row,d,e,j,g,k,f,h,c,a,b]
 . rcases m with rfl | rfl
   . rw[sN.CI acA];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acD];linarith only[row,d,e,j,g,k,f,h,c,a,b]
 . rcases m with rfl | rfl
   . rw[sN.CI acB];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acE];linarith only[row,d,e,j,g,k,f,h,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
  (f:Model c e q)(b:Xo f)
  (h: ∀ i,f.k i<=3)(o:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(m:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (l: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (g: ¬ (0<=(-900385874)+5031*((f.WF:ℤ)-5242874)+2644*(count f.k 3:ℤ)+4042*(tM f:ℤ)\/0<=(-6037201)+4042*(tM f:ℤ)\/0<=288913282089961-1000000000*((f.WF:ℤ)-5242874)-2337121664*(count f.k 0:ℤ)-1168479172*(count f.k 1:ℤ)+1139983169*(count f.k 3:ℤ)+113296026*(tM f:ℤ)+102698115*(d.natDegree:ℤ)))
  (j:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at g
 obtain⟨hw,hg,_⟩:=g
 refine ass.cdU adI rfl rfl rfl n f b h o n3 d m S P Az a l 46845514999 438703200 5939999900000000000 ⟨true,1601,10823484753,277,103,427743,16452527105,(if q=1 then 24715933613 else 42485732146),0,0⟩ ?_ ?_ ?_ j
 . rcases n with rfl|rfl<;>decide+kernel
 . change 2*((8413:ℤ)*1476421+1322*(count f.k 3:ℤ)+2021*(tM f:ℤ))-1+5031*((f.WF:ℤ)-1048574)<=(46845514999:ℤ)
   omega
 . right;change 2*(2021:ℤ)*(tM f:ℤ)+5031*86000<=(438703200:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.enR
namespace ProximityPrize.SubmissionBinaryLower.fHX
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma aDQ:oN 1048575 3280 27781 3281 = ![5384121,11773277920,0,12345159008325040,30372177450231679660,0,0,0]:=awh (by decide+kernel)
private lemma aDR:oN 1048575 3280 27781 27781 = ![85756371,1259994512670,0,1321198608445906290,24573093125767593627160,0,0,0]:=avX aDQ (by decide+kernel)
private lemma bAb:oN 1048575 3280 27781 27782 = ![85759651,1260085634350,0,1321294156356134730,24575747542261649918800,0,0,0]:=avY aDR (by decide+kernel)
lemma Vi:oN 1048575 3280 27781 31062 = ![91138851,1415409137270,5883947720,1484162486667955850,29281914677011965677380,181522050357613223860,173113096184240,9651144574920]:=avZ bAb (by decide+kernel)
private lemma aDO:oN 1048575 3279 27777 3280 = ![5380840,11762516240,0,12333874585099880,30335164542053154860,0,0,0]:=awh (by decide+kernel)
private lemma aDP:oN 1048575 3279 27777 27778 = ![85722031,1259340706808,0,1320513044060640071,24557650823850942004268,0,0,0]:=avX aDO (by decide+kernel)
private lemma aS4:oN 1048575 3279 27777 31056 = ![91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680]:=avZ aDP (by decide+kernel)
lemma VA:oN 1048575 3279 27777 31057 = ![91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680]:=avY aS4 (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9555,3280,0,2702,63,27781,40901,43937324157,319834513,523741817,523879577,1000000000000000000000,false,0,2,⟨true,984,127817220096,22,114,427732,10112124382,137927247326,0,0⟩,⟨true,984,127817220096,22,114,427732,10112124382,270799564841,0,0⟩,91138851,1415409137270,5883947720,1484162486667955850,29281914677011965677380,181522050357613223860,173113096184240,9651144574920,91097951,1414546205168,5878568520,1483257637751715951,29259535764241207399288,181328361433250676260,172928379838720,9639382058680,254001848110,1912706283408380,253936503370,1912118807774540,253879209685,1911520041322250,257625574531,1950693386682878,257443821224,1948881080135580,254001848110,1912706283408380,253821922559,1910921400199332,432811309073,4032068398482052,432470859535,4027879421889950⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-14628436045663635424340) 47710391471119995 120019128561150270 60006129183353040 (-52386127604118772) 343189032740274 (-2817156663882680)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-14627624526343130296440) 47710388100495808 120019120082170256 60006124944105716 (-52381132772348448) 342858204025260 (-2817374170917920)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-14627213922278697303760) 47710170593460568 120019120082170256 60006124944105716 (-52382208332630048) 342833126194860 (-2816938957817040)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-29256872063400061179500) 95420782851142039 240038256893138918 120012258252131828 (-104772255108213170) 686378064825096 (-5634313322386160)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-29255249024759050923700) 95420776109893665 240038239935178890 120012249773637180 (-104762265444672522) 685716407395068 (-5634748336456640)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-29254427816630184938340) 95420341095823185 240038239935178890 120012249773637180 (-104764416565235722) 685666251734268 (-5633877910254880)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(g:0<=E)(k:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(f:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(h:tau<=t)
  (l: ¬ (0<=(-1155390593)+3280*t+5404*n₃+126*E\/0<=(-20061409)+126*E\/0<=306618607974773-1000000000*t-2515587737*n₀-1257721869*n₁+1097925405*n₃-7185745*E+59042735*tau)):
  MC q t n₀ n₁ n₃ E tau:=by
 push Not at l
 obtain⟨_,_,row⟩:=l
 refine⟨?_,?_,?_⟩
 . rcases m with rfl | rfl
   . rw[sN.CI acz];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acC];linarith only[row,d,e,j,g,k,f,h,c,a,b]
 . rcases m with rfl | rfl
   . rw[sN.CI acA];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acD];linarith only[row,d,e,j,g,k,f,h,c,a,b]
 . rcases m with rfl | rfl
   . rw[sN.CI acB];linarith only[row,d,e,j,g,k,f,h,c,a,b]
   . rw[sN.CI acE];linarith only[row,d,e,j,g,k,f,h,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
  (f:Model c e q)(b:Xo f)
  (h: ∀ i,f.k i<=3)(o:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(m:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (l: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (g: ¬ (0<=(-1155390593)+3280*((f.WF:ℤ)-5242874)+5404*(count f.k 3:ℤ)+126*(tM f:ℤ)\/0<=(-20061409)+126*(tM f:ℤ)\/0<=306618607974773-1000000000*((f.WF:ℤ)-5242874)-2515587737*(count f.k 0:ℤ)-1257721869*(count f.k 1:ℤ)+1097925405*(count f.k 3:ℤ)-7185745*(tM f:ℤ)+59042735*(d.natDegree:ℤ)))
  (j:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at g
 obtain⟨hw,hg,_⟩:=g
 refine ass.cdU adI rfl rfl rfl n f b h o n3 d m S P Az a l 43128628702 302141408 5939999900000000000 ⟨true,1103,10867012326,254,131,427715,11333319234,(if q=1 then 20439829538 else 36093332731),0,0⟩ ?_ ?_ ?_ j
 . rcases n with rfl|rfl<;>decide+kernel
 . change 2*((9555:ℤ)*1476421+2702*(count f.k 3:ℤ)+63*(tM f:ℤ))-1+3280*((f.WF:ℤ)-1048574)<=(43128628702:ℤ)
   omega
 . right;change 2*(63:ℤ)*(tM f:ℤ)+3280*86000<=(302141408:ℤ)+1
   omega
