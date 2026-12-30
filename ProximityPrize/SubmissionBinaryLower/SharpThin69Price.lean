import ProximityPrize.SubmissionBinaryLower.SharpThin69Cost
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u1U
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
 21820067711-2586*(n₀+LG)+2802*Lc-2586*E+2702*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 2820:ℤ)*(T+1)-q*(Sv m 2820) -
  ((Qc (m-k) 2819:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 2819))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=351607829*q
 (W+1)*((T+1)*46549532-q*449726663972-h*3739615630) -
  (T+1)*471572071051235100+q*5696263094940615633040+h*70242635883645069815 -
  MW*((T+1)*3739615630-q*66988669186720-h*5273792444830)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=351607829*q
 (W-WF+2)*((T-H+1)*46521750-q*449341950750-h*3735639430) -
  (T-H+1)*471168670446903000+q*5689947675951385365750+h*70150322454190932215 -
  MW*((T-H+1)*3735639430-q*66900632145340-h*5266317189770)
def Baw (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=351607829*q
 n₀*tW q T H 5552 0+
 LG*tW q T H 5552 1+
 (E-N)*tW q T H 5552 2+
 N*tW q T H 6903 2+
 ABk*tW q T H 6845 2+
 Lc*tW q T H 8246 3+
 ABk*((AEF 6845 2820 1293 16503)*((T:ℤ)+2820*H+1)-217437528175*q)+
 N*(5635021*((T:ℤ)+1)+134178826054*H)
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N
def udx (q:ℕ) (t n₀ LG Lc E MW N:ℤ):Prop:=
 1048575*19323+2820*MW<=AA7 n₀ LG Lc E N/\
 1048575*19318+2819*MW<=AA7 n₀ LG Lc E N-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=80000)
  (vK:0<=(801762586:ℤ)-t-2820*MW+2702*N-2576*n₀-2576*LG+10540*Lc)
  (row:290994509660<=1000000*t+2349896*n₀+1174828*LG-1187785*Lc-85475*MW+156100*N):
  udx q t n₀ LG Lc E MW N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[vK,ec,ht,he,hv,hz,nt]
 .unfold AA7;linarith only[vK,ec,hz,he,hv,ht,nt]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,AA7,AgX,AgV,Baw,tW,AEF,
    DKG.1,DKG.2,DKE.1,DKE.2,DKF.1,DKF.2,DKD.1,DKD.2,DKK.1,DKK.2,DKJ.1,DKJ.2,DKI.1,DKI.2,DKH.1,DKH.2,DKM.1,DKM.2,DKL.1,DKL.2]<;>
   linarith only[small,nt,row,Sf,TI,hv,he,hz,ht,vK,ec]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
  (t n₀ LG Lc E MW N:ℤ) (pass:udx q t n₀ LG Lc E MW N):
  0<ACW q H h t n₀ LG Lc E MW N:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0<ACW q (5*q) 0 t n₀ LG Lc E MW N:=c0
 have p1:0<ACW q (42*q) 0 t n₀ LG Lc E MW N:=c1
 have p2:0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=c2
 have eq:37*(q:ℤ)*ACW q H h t n₀ LG Lc E MW N=
   (42*(q:ℤ)-H)*ACW q (5*q) 0 t n₀ LG Lc E MW N+
   ((H:ℤ)-5*q-h)*ACW q (42*q) 0 t n₀ LG Lc E MW N+
   (h:ℤ)*ACW q (42*q) (37*q) t n₀ LG Lc E MW N:=by
  unfold ACW AgX AgV Baw tW;push_cast;ring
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
end ProximityPrize.SubmissionBinaryLower.u1U
