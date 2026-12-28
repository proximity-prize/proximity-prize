import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uow:
  JrG 1048575 4352 25372 4352 =
   ![9472128,27475485952,0,0x665aa0b7800880,0x518d053d344ac5bc0,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  JrG 1048575 4352 25372 25372 =
   ![100961678,1387147428022,0,0x142f856b874eacca,0x54133da8158f0cf89f4,0,0,0]:=by
 apply udB 1048575 4352 25372 4352 10510 0 4353 0 4352 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 4352 25372 =
   (100961678,1387147428022,0x142f856b874eacca,0x54133da8158f0cf89f4):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 4351 25367 4351 =
   ![9467776,27456550400,0,0x664891c9316f00,0x5179d680efac97540,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  JrG 1048575 4351 25367 25367 =
   ![100918900,1386283071100,0,0x142c4d1b1f799d78,0x5401943d6cbaf556da4,0,0,0]:=by
 apply udB 1048575 4351 25367 4351 10508 0 4352 0 4351 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 4351 25367 =
   (100918900,1386283071100,0x142c4d1b1f799d78,0x5401943d6cbaf556da4):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*25371<=W) (r:q*25371<=T+1):
  (YQd 1048575 W 4352 q T 25371 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
    (((T:ℤ)+1)*0x142f856b874eacca-q*0x54133da8158f0cf89f4):=by
 have ss:=ulF 1048575 W 4352 q T 25371 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*25366<=W-WF) (r:q*25366<=T-H+1):
  (YQd 1048575 (W-WF) 4351 q (T-H) 25366 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
    (((T:ℤ)-H+1)*0x142c4d1b1f799d78-q*0x5401943d6cbaf556da4):=by
 have cs:=ulF 1048575 (W-WF) 4351 q (T-H) 25366 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,3055,10201243960,289,72,428253,31372972079,(if q=1 then 41572118887 else 67458888172),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 8514 42779 46064999048 800336000 q (189113040*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem x3I:Jcl 8514 4352=248633975459/\JQS 8514 4352=0x66a63a5cb5b02:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3J:Jcl 8513 4351=248524434335/\JQS 8513 4351=0x6696dc6c8f7c0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3K:Jcl 8514 4351=248589063901/\JQS 8514 4351=0x66a00a5673f7e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3L:Jcl 8512 4351=248459813472/\JQS 8512 4351=0x668daf0ffb180:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3M:Jcl 12162 4352=542387404355/\JQS 12162 4352=5234958984974146:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3N:Jcl 12160 4351=542090191680/\JQS 12160 4351=5231171724187200:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3O:Jcl 12161 4351=542186561087/\JQS 12161 4351=5232458713800256:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3P:Jcl 8892 4352=273692290790/\JQS 8892 4352=0x74d19bf57426c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3Q:Jcl 8890 4351=273506614545/\JQS 8890 4351=0x74b690b9c5646:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3R:Jcl 10510 4352=395009007721/\JQS 10510 4352=0xc0572294ace4e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem x3S:Jcl 10507 4351=394688832702/\JQS 10507 4351=0xc021b74452e88:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26734100111-756*(n₀+n₁)+3236*n₃-756*E+7296*N
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 4352:ℤ)*(T+1)-q*(JQS m 4352) -
  ((Jcl (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=188930256*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*0x142f856b874eacca+q*0x54133da8158f0cf89f4+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=188930256*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*0x142c4d1b1f799d78+q*0x5401943d6cbaf556da4+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=188930256*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q) +
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def kYS (q:ℕ) (de:ℤ):ℤ:=4672*5*(160*de*(190030996*q+1)+19500000000*(320*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+320*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*kYS q de
def udx (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de/\
 1048575*25366+0*tau<=affineWeight n₀ n₁ n₃ E (N+M)+320*de-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (a8:0<=n₀) (a9:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:0<=t)
  (ec:E+3*n₃<=279038) (mn:0<=M) (small:0<=N) (nt:N<=51000) (zn:0<=zc) (dn:0<=de) (mm:M<=51000) (dd:de<=423126) (a7:7296*(N+M)+320*de<=450000000)
  (room:0<=(-80248942:ℤ)-t-0*tau+7296*(N+M)+320*de-756*n₀-756*n₁+5504*n₃)
  (row:317021*1000000<=1000000*t+2561511*n₀+1280670*n₁-1201544*n₃+0*tau+258500*N+182000*M+330000*zc+60000*de):
  udx q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,kYS,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    x3O.1,x3O.2,x3I.1,x3I.2,x3J.1,x3J.2,x3K.1,x3K.2,x3L.1,x3L.2,x3M.1,x3M.2,x3N.1,x3N.2,x3P.1,x3P.2,x3Q.1,x3Q.2,x3R.1,x3R.2,x3S.1,x3S.2] <;>
   linarith only[zn,dn,dd,mm,a7,ec,mn,small,nt,row,a8,a9,hv,he,hz]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:udx q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin kYS sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
end ProximityPrize.SubmissionBinaryLower.une
