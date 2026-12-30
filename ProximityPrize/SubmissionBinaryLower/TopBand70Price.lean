import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uow:
  PU 1048575 4352 25372 4352=
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 AGC (by decide+kernel)
private theorem uox:
  PU 1048575 4352 25372 25372=
   ![100961678,1387147428022,0,1454527901542034634,24814607220199201409524,0,0,0]:=AGB uow (by decide+kernel)
private theorem uoy:
  AiE 1048575 4352 25372=
   (100961678,1387147428022,1454527901542034634,24814607220199201409524):=by
 rw[uj1,uox];rfl
private theorem uot:
  PU 1048575 4351 25367 4351=
   ![9467776,27456550400,0,28790238607404800,93935351016310011200,0,0,0]:=
 AGC (by decide+kernel)
private theorem uou:
  PU 1048575 4351 25367 25367=
   ![100918900,1386283071100,0,1453621558621347192,24794244569910333500836,0,0,0]:=AGB uot (by decide+kernel)
private theorem uov:
  AiE 1048575 4351 25367=
   (100918900,1386283071100,1453621558621347192,24794244569910333500836):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*25371<=W) (r:q*25371<=T+1):
  (AUh 1048575 W 4352 q T 25371 1:ℤ)=
   ((W:ℤ)+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
    (((T:ℤ)+1)*1454527901542034634-q*24814607220199201409524):=by
 have ss:=ulF 1048575 W 4352 q T 25371 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*25366<=W-WF) (r:q*25366<=T-H+1):
  (AUh 1048575 (W-WF) 4351 q (T-H) 25366 2:ℤ)=
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
    (((T:ℤ)-H+1)*1453621558621347192-q*24794244569910333500836):=by
 have cs:=ulF 1048575 (W-WF) 4351 q (T-H) 25366 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def BL9 (q:ℕ):AQc:=
 ⟨true,2953,10886803562,271,71,428014,30387649183,(if q=1 then 41272355593 else 67352023097),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 8514 42779 46098870263 811189888 q (195246816*q)
   (5936200000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem F9H:Qc 8514 4352=248633975459/\Sv 8514 4352=1805826076138242:=
 ubt.O3 (by decide+kernel)
theorem F9F:Qc 8513 4351=248524434335/\Sv 8513 4351=1804770067675072:=
 ubt.O3 (by decide+kernel)
theorem F9G:Qc 8514 4351=248589063901/\Sv 8514 4351=1805400867815294:=
 ubt.O3 (by decide+kernel)
theorem F9E:Qc 8512 4351=248459813472/\Sv 8512 4351=1804139415712128:=
 ubt.O3 (by decide+kernel)
theorem F9D:Qc 12162 4352=542387404355/\Sv 12162 4352=5234958984974146:=
 ubt.O3 (by decide+kernel)
theorem F9B:Qc 12160 4351=542090191680/\Sv 12160 4351=5231171724187200:=
 ubt.O3 (by decide+kernel)
theorem F9C:Qc 12161 4351=542186561087/\Sv 12161 4351=5232458713800256:=
 ubt.O3 (by decide+kernel)
theorem F9J:Qc 8892 4352=273692290790/\Sv 8892 4352=2055097816662636:=
 ubt.O3 (by decide+kernel)
theorem F9I:Qc 8890 4351=273506614545/\Sv 8890 4351=2053239375418950:=
 ubt.O3 (by decide+kernel)
theorem F9A:Qc 10510 4352=395009007721/\Sv 10510 4352=3383687597706830:=
 ubt.O3 (by decide+kernel)
theorem F8z:Qc 10507 4351=394688832702/\Sv 10507 4351=3380016658591368:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def AA7 (n₀ LG Lc E N:ℤ):ℤ:=
 26730013391-756*(n₀+LG)+3236*Lc-756*E+7296*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 4352:ℤ)*(T+1)-q*(Sv m 4352) -
  ((Qc (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 4351))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=195064032*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*1454527901542034634+q*24814607220199201409524+h*0 -
  MW*((T+1)*0-q*0-h*0)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=195064032*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*1453621558621347192+q*24794244569910333500836+h*0 -
  MW*((T-H+1)*0-q*0-h*0)
def Baw (q H:ℕ) (n₀ LG Lc ABk E N M zc:ℤ):ℤ:=
 let T:ℕ:=195064032*q
 n₀*tW q T H 8514 0+
 (LG-M)*tW q T H 8514 1+
 M*tW q T H 12162 1+
 M*(55531680*((T:ℤ)+4352*H+1))+
 (E-N)*tW q T H 8514 2+
 N*tW q T H 12162 2+
 ABk*tW q T H 8892 2+
 Lc*tW q T H 10510 3+
 ABk*((AEF 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def FlZ (q:ℕ) (de:ℤ):ℤ:=4672*5*(160*de*(197052956*q+1)+19224000000*(320*42*q))
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E (N+M)+320*de
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N M zc -2*FlZ q de
def udx (q:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):Prop:=
 1048575*25371+0*MW<=AA7 n₀ LG Lc E (N+M)+320*de/\
 1048575*25366+0*MW<=AA7 n₀ LG Lc E (N+M)+320*de-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<ACW q (42*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N M zc de
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N M zc de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428676) (Cyd:7296*(N+M)+320*de<=450000000)
  (vK:0<=(-92178417:ℤ)-t-0*MW+7296*(N+M)+320*de-756*n₀-756*LG+5504*Lc)
  (row:318857765592<=1000000*t+2561525*n₀+1280677*LG-1201551*Lc+0*MW+257936*N+181857*M+332583*zc+61167*de):
  udx q t n₀ LG Lc E MW N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[mn,dn,vK,ec,ht]
 .unfold AA7;linarith only[mn,dn,vK,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,FlZ,AA7,AgX,AgV,Baw,tW,AEF,
    F9C.1,F9C.2,F9H.1,F9H.2,F9F.1,F9F.2,F9G.1,F9G.2,F9E.1,F9E.2,F9D.1,F9D.2,F9B.1,F9B.2,F9J.1,F9J.2,F9I.1,F9I.2,F9A.1,F9A.2,F8z.1,F8z.2]<;>
   linarith only[zn,dn,dd,mm,Cyd,ec,mn,small,nt,row,Sf,TI,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N M zc de:ℤ) (pass:udx q t n₀ LG Lc E MW N M zc de):
  0<ACW q H h t n₀ LG Lc E MW N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<ACW q (5*q) 0 t n₀ LG Lc E MW N M zc de:=c0
 have p1:0<ACW q (42*q) 0 t n₀ LG Lc E MW N M zc de:=c1
 have p2:0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=c2
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E MW N M zc de=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E MW N M zc de+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E MW N M zc de+
   (h:ℤ)*ACW q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=by
  unfold ACW FlZ AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
def DZM (q:ℕ) (de:ℤ):ℤ:=4952*5*(300*de*(197052956*q+1)+19224000000*(600*42*q))
def Bxt (q H h:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E (N+M)+600*de
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N M zc -2*DZM q de
def FLv (q:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):Prop:=
 1048575*25371+0*MW<=AA7 n₀ LG Lc E (N+M)+600*de/\
 1048575*25366+0*MW<=AA7 n₀ LG Lc E (N+M)+600*de-(t+5242874)/\
 0<Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de
attribute [local irreducible] Qc Sv in
theorem HSO (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N M zc de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428676) (K2:de<=t) (Cyd:7296*(N+M)+600*de<=450000000)
  (vK:0<=(-92178417:ℤ)-t-0*MW+7296*(N+M)+600*de-756*n₀-756*LG+5504*Lc)
  (row:319587792477<=1000000*t+2561525*n₀+1280677*LG-1201551*Lc+0*MW+257936*N+181857*M+332583*zc+106319*de):
  FLv q t n₀ LG Lc E MW N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[mn,dn,vK,ec,ht]
 .unfold AA7;linarith only[mn,dn,vK,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[Bxt,DZM,AA7,AgX,AgV,Baw,tW,AEF,
    F9C.1,F9C.2,F9H.1,F9H.2,F9F.1,F9F.2,F9G.1,F9G.2,F9E.1,F9E.2,F9D.1,F9D.2,F9B.1,F9B.2,F9J.1,F9J.2,F9I.1,F9I.2,F9A.1,F9A.2,F8z.1,F8z.2]<;>
   linarith only[zn,dn,dd,K2,mm,Cyd,ec,mn,small,nt,row,Sf,TI,hv,he,hz]
theorem IzK (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N M zc de:ℤ) (pass:FLv q t n₀ LG Lc E MW N M zc de):
  0<Bxt q H h t n₀ LG Lc E MW N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de:=c0
 have p1:0<Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de:=c1
 have p2:0<Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=c2
 have eq:37*(q:ℤ)*Bxt q H h t n₀ LG Lc E MW N M zc de=
   (42*(q:ℤ)-H)*Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de+
   ((H:ℤ)-5*q-h)*Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de+
   (h:ℤ)*Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=by
  unfold Bxt DZM AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
namespace LowCost77
def BL9 (q:ℕ):AQc:=
 ⟨true,1938,10941812309,268,90,427995,19905883894,(if q=1 then 30845599051 else 51739392123),0,0⟩
theorem B1K (q:ℕ) (hq:q=1\/q=2):
  uhe.A1e 8514 42779 45818870263 531189888 q (298101007*q)
   (5936200000000000000*q) (BL9 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=297918223*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*1454527901542034634+q*24814607220199201409524+h*0 -
  MW*((T+1)*0-q*0-h*0)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=297918223*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*1453621558621347192+q*24794244569910333500836+h*0 -
  MW*((T-H+1)*0-q*0-h*0)
def Baw (q H:ℕ) (n₀ LG Lc ABk E N M zc:ℤ):ℤ:=
 let T:ℕ:=297918223*q
 n₀*tW q T H 8514 0+
 (LG-M)*tW q T H 8514 1+
 M*tW q T H 12162 1+
 M*(55531680*((T:ℤ)+4352*H+1))+
 (E-N)*tW q T H 8514 2+
 N*tW q T H 12162 2+
 ABk*tW q T H 8892 2+
 Lc*tW q T H 10510 3+
 ABk*((AEF 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def DZM (q:ℕ) (de:ℤ):ℤ:=4952*5*(300*de*(301143107*q+1)+19043208821*(600*42*q))
def Bxt (q H h:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E (N+M)+600*de
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N M zc -2*DZM q de
def FLv (q:ℕ) (t n₀ LG Lc E MW N M zc de:ℤ):Prop:=
 1048575*25371+0*MW<=AA7 n₀ LG Lc E (N+M)+600*de/\
 1048575*25366+0*MW<=AA7 n₀ LG Lc E (N+M)+600*de-(t+5242874)/\
 0<Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de/\
 0<Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de
attribute [local irreducible] Qc Sv in
theorem HSO (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N M zc de:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=428676) (K2:de<=t) (Cyd:7296*(N+M)+600*de<=170000000)
  (vK:0<=(-92178417:ℤ)-t-0*MW+7296*(N+M)+600*de-756*n₀-756*LG+5504*Lc)
  (row:319154238755<=1000000*t+2561506*n₀+1280667*LG-1201541*Lc+0*MW+259001*N+182159*M+332575*zc+106598*de):
  FLv q t n₀ LG Lc E MW N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[mn,dn,vK,ec,ht]
 .unfold AA7;linarith only[mn,dn,vK,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[Bxt,DZM,AA7,AgX,AgV,Baw,tW,AEF,
    F9C.1,F9C.2,F9H.1,F9H.2,F9F.1,F9F.2,F9G.1,F9G.2,F9E.1,F9E.2,F9D.1,F9D.2,F9B.1,F9B.2,F9J.1,F9J.2,F9I.1,F9I.2,F9A.1,F9A.2,F8z.1,F8z.2]<;>
   linarith only[zn,dn,dd,K2,mm,Cyd,ec,mn,small,nt,row,Sf,TI,hv,he,hz]
theorem IzK (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N M zc de:ℤ) (pass:FLv q t n₀ LG Lc E MW N M zc de):
  0<Bxt q H h t n₀ LG Lc E MW N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de:=c0
 have p1:0<Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de:=c1
 have p2:0<Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=c2
 have eq:37*(q:ℤ)*Bxt q H h t n₀ LG Lc E MW N M zc de=
   (42*(q:ℤ)-H)*Bxt q (5*q) 0 t n₀ LG Lc E MW N M zc de+
   ((H:ℤ)-5*q-h)*Bxt q (42*q) 0 t n₀ LG Lc E MW N M zc de+
   (h:ℤ)*Bxt q (42*q) (37*q) t n₀ LG Lc E MW N M zc de:=by
  unfold Bxt DZM AgX AgV Baw tW;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! KG
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 .have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 .have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end LowCost77
end ProximityPrize.SubmissionBinaryLower.une
