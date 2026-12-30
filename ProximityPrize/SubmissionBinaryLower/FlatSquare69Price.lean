import ProximityPrize.SubmissionBinaryLower.FlatSquare69Cost
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uu8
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
 26459965463-2772*(n₀+LG)-66*Lc-2772*E+0*N
def tW (q T H m k:ℕ):ℤ:=
 (Qc m 3288:ℤ)*(T+1)-q*(Sv m 3288) -
  ((Qc (m-k) 3287:ℤ)*((T:ℤ)-H+1)-q*(Sv (m-k) 3287))
def AgX (q h:ℕ) (W MW:ℤ):ℤ:=
 let T:ℤ:=580040731*q
 (W+1)*((T+1)*66559240-q*782952977400-h*5927099500) -
  (T+1)*820984808870451720+q*12102926059632960757040+h*136004566330430558390 -
  MW*((T+1)*5927099500-q*129704199457280-h*9745632676780)
def AgV (q H h:ℕ) (W WF MW:ℤ):ℤ:=
 let T:ℤ:=580040731*q
 (W-WF+2)*((T-H+1)*66525850-q*782393887858-h*5921694028) -
  (T-H+1)*820398561642096808+q*12091772703691644323990+h*135852589119988010990 -
  MW*((T-H+1)*5921694028-q*129559262539832-h*9733783883252)
def Baw (q H:ℕ) (n₀ LG Lc ABk E N:ℤ):ℤ:=
 let T:ℕ:=580040731*q
 n₀*tW q T H 6991 0+
 LG*tW q T H 6991 1+
 (E-N)*tW q T H 6991 2+
 N*tW q T H 6991 2+
 ABk*tW q T H 8377 2+
 Lc*tW q T H 8344 3+
 ABk*((AEF 8377 3288 1386 20239)*((T:ℤ)+3288*H+1)-331027308843*q)+
 N*(0*((T:ℤ)+1)+0*H)
def ACW (q H h:ℕ) (t n₀ LG Lc E MW N:ℤ):ℤ:=
 let W:=AA7 n₀ LG Lc E N
 AgX q h W MW-AgV q H h W (t+5242874) MW -
  2*Baw q H n₀ LG Lc (2097152-n₀-LG-Lc-E) E N
def udx (q:ℕ) (t n₀ LG Lc E MW N:ℤ):Prop:=
 1048575*23527+3288*MW<=AA7 n₀ LG Lc E N/\
 1048575*23522+3287*MW<=AA7 n₀ LG Lc E N-(t+5242874)/\
 0<ACW q (5*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) 0 t n₀ LG Lc E MW N/\
 0<ACW q (42*q) (37*q) t n₀ LG Lc E MW N
attribute [local irreducible] Qc Sv in
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW N:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW) (ht:0<=t)
  (ec:E+3*Lc<=289412) (small:0<=N) (nt:N<=289412)
  (FzO:LG<=428676) (K2:MW<=428676)
  (vK:0<=(1787065694:ℤ)-t-3288*MW+0*N-2770*n₀-2770*LG-66*Lc-2770*E)
  (row:294334364934<=1000000*t+2438450*n₀+1219161*LG-1153087*Lc-81240*MW+0*N):
  udx q t n₀ LG Lc E MW N:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .unfold AA7;linarith only[vK,ec,ht,he,hv,hz]
 .unfold AA7;linarith only[vK,ec,hz,he,hv,ht]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[ACW,AA7,AgX,AgV,Baw,tW,AEF,
    Mq3.1,Mq3.2,Mq1.1,Mq1.2,Mq2.1,Mq2.2,Mq0.1,Mq0.2,Mqx.1,Mqx.2,Mqw.1,Mqw.2,Mqv.1,Mqv.2,Mqu.1,Mqu.2]<;>
   linarith only[ec,FzO,K2,row,Sf,TI,hv,he,hz,vK,ht]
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
end ProximityPrize.SubmissionBinaryLower.uu8
