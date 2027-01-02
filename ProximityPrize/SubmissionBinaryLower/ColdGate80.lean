import ProximityPrize.SubmissionBinaryLower.SP83
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.fFR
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
private lemma aDQ:oN 1048575 2183 18959 2184 = ![2386020,3472454440,0,3641127178195780,5962345754295589750,0,0,0]:=awh (by decide+kernel)
private lemma aDR:oN 1048575 2183 18959 18960 = ![39016416,390710689948,0,409689420003075148,5199319182557287665010,0,0,0]:=avX aDQ (by decide+kernel)
private lemma bPX:oN 1048575 2183 18959 21142 = ![41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020]:=avZ aDR (by decide+kernel)
lemma Vi:oN 1048575 2183 18959 21143 = ![41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020]:=avY bPX (by decide+kernel)
private lemma aDO:oN 1048575 2182 18955 2183 = ![2383836,3467686768,0,3636127918912216,5951432371279569538,0,0,0]:=awh (by decide+kernel)
private lemma aDP:oN 1048575 2182 18955 18955 = ![38988726,390326470926,0,409286537590601202,5192828626842003438928,0,0,0]:=avX aDO (by decide+kernel)
private lemma aWZ:oN 1048575 2182 18955 18956 = ![38990908,390367830736,0,409329906450992481,5193650683590720132373,0,0,0]:=avY aDP (by decide+kernel)
lemma VA:oN 1048575 2182 18955 21138 = ![41371470,437224035458,1732652012,458462147854439078,6161372655635865153850,36420336242814775342,34733175097712,1890756210252]:=avZ aWZ (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨6439,2183,0,2470,646,18959,27691,29611896409,574871587,326891079,326982765,1000000000000000000000,false,0,2,⟨true,1765,118447144960,16,64,427782,18160812074,136605859882,0,0⟩,⟨true,1765,118447144960,16,64,427782,18160812074,264132418782,0,0⟩,41399160,437620168200,1735034756,458877522693479280,6168355029886349545560,36478608421689941962,34788747836024,1894223897020,41371470,437224035458,1732652012,458462147854439078,6161372655635865153850,36420336242814775342,34733175097712,1890756210252,76927867240,389573617872250,76898074764,389393895303462,76872350182,389212944980879,94465476209,518666233922746,94371272422,517989285930914,76927867240,389573617872250,76846629965,389032050862036,153820709825,1030282816926330,153648892028,1028770648447063⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-4159790532107824578664) 13523527078594792 33632967607654998 16815056980488864 (-14504717981518524) 827212994180082 (-778850850045268)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4159582849498996642520) 13523525547850402 33632963800739872 16815055077192806 (-14502839471624586) 824705992683016 (-778914958169712)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4159439135591827892056) 13523461439725958 33632963800739872 16815055077192806 (-14503274989572906) 824592087988840 (-778786653759296)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-8319581051491997145056) 27047054115818114 67265935112420398 33630113909537294 (-29009435918664604) 1654425985827844 (-1557701697707792)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-8319165686274341272768) 27047051054329334 67265927498590146 33630110102945178 (-29005678898876728) 1649411982833712 (-1557829913956680)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-8318878258460003771840) 27046922838080446 67265927498590146 33630110102945178 (-29006549934773368) 1649184173445360 (-1557573305135848)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(g:0<=E)(k:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(f:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(h:tau<=t)
  (l: ¬ (0<(-1432385774)+2183*t+4940*n₃+1292*E\/0<(-387133588)+1292*E\/0<=3076085838469-10000000*t-24870083*n₀-12433986*n₁+10724534*n₃-609762*E+575879*tau)):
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
  (g: ¬ (0<(-1432385774)+2183*((f.WF:ℤ)-5242874)+4940*(count f.k 3:ℤ)+1292*(tM f:ℤ)\/0<(-387133588)+1292*(tM f:ℤ)\/0<=3076085838469-10000000*((f.WF:ℤ)-5242874)-24870083*(count f.k 0:ℤ)-12433986*(count f.k 1:ℤ)+10724534*(count f.k 3:ℤ)-609762*(tM f:ℤ)+575879*(d.natDegree:ℤ)))
  (j:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 push Not at g
 obtain⟨hw,hg,_⟩:=g
 refine ass.cdU adI rfl rfl rfl n f b h o n3 d m S P Az a l 29602922551 574871587 5939900000000000000 ⟨true,1765,10764681216,176,84,427762,18161661045,(if q=1 then 28924245109 else 48768764734),0,0⟩ ?_ ?_ ?_ j
 . rcases n with rfl|rfl<;>decide+kernel
 . change 2*((6439:ℤ)*1476421+2470*(count f.k 3:ℤ)+646*(tM f:ℤ))-1+2183*((f.WF:ℤ)-1048574)<=(29602922551:ℤ)
   omega
 . right;change 2*(646:ℤ)*(tM f:ℤ)+2183*86000<=(574871587:ℤ)+1
   omega
