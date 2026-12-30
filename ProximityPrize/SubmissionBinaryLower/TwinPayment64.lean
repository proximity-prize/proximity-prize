import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
set_option Elab.async false
set_option linter.all false
section UnitFreshSplit64
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucZ ucK
open udD (VJ)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (VF)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
theorem H9W (hq:q=1\/q=2) (Wv:ANY f)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (Rl:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (Kw:∀ i,f.k i<=3)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  AFe Kc Kl q S P Az (uhT q) \/
  1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
    1122903*(count f.k 3:ℤ)-74742*(den.natDegree:ℤ)+31034*(VF f:ℤ)<295767*1000000:=by
 apply or_iff_not_imp_left.mpr
 intro A9E
 by_contra! row
 apply A9E
 have ev:=uqZ Wv
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=Wv.A2j
 have Ajc:(three f).card=count f.k 3:=rfl
 have pass:=uAC0.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,cost,sub,cov,ALi,tot⟩:=
  uAC0.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
 refine ⟨E',n,parts,cost,sub,cov,ALi,tot.trans ?_⟩
 unfold uhT ASq ASp
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitFreshSplit64
section UnitTwinPayment64
namespace ProximityPrize.SubmissionBinaryLower.uAYa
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 10484
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem A7s:PU 1048575 1756 15607 1757=![1544403,1807981112,0,1895802890524844,2497246357543850759,0,0,0]:=
 AGC (by decide+kernel)
private theorem A7q:PU 1048575 1756 15607 15607=![25871928,213007392862,0,223354204712794294,2332858819507600471409,0,0,0]:=AGB A7s (by decide+kernel)
private theorem A7r:PU 1048575 1756 15607 15608=![25873684,213034798754,0,223382941844457304,2333307319921465068479,0,0,0]:=AG9 A7q (by decide+kernel)
theorem ufc:PU 1048575 1756 15607 17364=![27415452,238000390724,903218794,249561235639503356,2757485008846623897824,15613057665875095781,14889787430848,793251712890]:=AI6 A7r (by decide+kernel)
private theorem A7p:PU 1048575 1755 15603 1756=![1542646,1804895820,0,1892567732008590,2491565419189308735,0,0,0]:=
 AGC (by decide+kernel)
private theorem A7n:PU 1048575 1755 15603 15604=![25852810,212804967720,0,223141946798457990,2330187333956571770475,0,0,0]:=AGB A7p (by decide+kernel)
private theorem A7o:PU 1048575 1755 15603 17358=![27392822,237735451982,901677026,249283427531670600,2753655009829932161310,15582151993044037005,14860313453748,791446817070]:=AI6 A7n (by decide+kernel)
theorem ufa:PU 1048575 1755 15603 17359=![27392822,237735451982,901677026,249283427531670600,2753655009829932161310,15582151993044037005,14860313453748,791446817070]:=AG9 A7o (by decide+kernel)
end
section
private def SI:UgZCore.SG:=
  ⟨5276,1756,796,1650,547,15607,22631,24018057507,462354191,327061308,327135060,5936200000000000000,true,93874474970,2,⟨true,1765,9917066498,155,82,428003,18142711633,28057680979,0,0⟩,⟨true,1765,9917066498,155,82,428003,18142711633,47045100528,0,0⟩,27415452,238000390724,903218794,249561235639503356,2757485008846623897824,15613057665875095781,14889787430848,793251712890,27392822,237735451982,901677026,249283427531670600,2753655009829932161310,15582151993044037005,14860313453748,791446817070,41666958052,172381207449131,41646840366,172282388171255,41629857220,172184672340465,51488071740,231609722611617,51425039071,231239164657285,56306888562,262556484670143,56239582555,262147513424225,74488631827,389455447463081,74382958236,388727995051313⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel)),(ubt.O3 (by decide+kernel))⟩
private theorem _aw:SI.checkAW 18206407725 1756 18201164850 1755 18920382303 (-1592) 1708 (-498)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-2749837756962703540440) 8958894348107906 22215448908657068 11106584586753880 (-9323484571687738) 592927462423662 (-504227694662342)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-2749922650181962217566) 8958893334573492 22215537388867326 11106674323716942 (-9322473900633660) 591590201104988 (-504261056712304)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-2750033374357594182144) 8958859972523530 22215628205169598 11106765140019214 (-9322571334204188) 591618609722156 (-504194275566964)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-5499675505518707367362) 17917788668822990 44430897749388574 22213169139548490 (-18646969114868228) 1185854923033472 (-1008455387782916)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-5499845291957224721614) 17917786641754162 44431074709809090 22213348613474614 (-18644947772760072) 1183180400396124 (-1008522111882840)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-5500066740308488650770) 17917719917654238 44431256342413634 22213530246079158 (-18645142639901128) 1183237217630460 (-1008388549592160)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:306962424104<=1000000*t+1239727*n₀+1239727*LG-1040696*Lc-56287*MW+66033*E):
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
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
end
end ProximityPrize.SubmissionBinaryLower.uAYa
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucZ ucK
open udD (VJ)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (VF)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
private theorem K2 (t a b v e τ:ℤ)
  (an:0<=a) (bn:0<=b) (vn:0<=v) (d:τ<=t)
  (pe:0<=e) (tg:306962424104+1106729*v+56287*τ<1000000*t+1239727*(a+b)+66033*(e+v)) (tn:0<=t):
  306962424104<=1000000*t+1239727*a+1239727*b-1040696*v-56287*τ+66033*e:=by
 linarith
theorem Rfn (hq:q=1\/q=2) (Wv:ANY f)
  (Sk:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (Rl:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (Kw:∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (many:¬ (1000000*(f.WF-5242874)+1239727*(count f.k 0+count f.k 1)+66033*(VF f+count f.k 3)<=306962424104+1106729*count f.k 3+56287*den.natDegree)):
  AFe Kc Kl q S P Az (uhT q):=by
 have ev:=uqZ Wv
 have h:=Wv.height
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=Wv.A2j
 have Ajc:(three f).card=count f.k 3:=rfl
 have wl:=Wv.lower
 have row:=K2 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (VF f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have pass:=uAYa.AQ4 q hq _ _ _ _ (VF f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,AAO,sub,cov,ALi,tot⟩:=
  uAYa.ugZ hq f Wv Kw upper (by omega) den red S P Az native O1 pass
 refine ⟨E',n,parts,AAO,sub,cov,ALi,tot.trans ?_⟩
 unfold uhT ASq ASp
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTwinPayment64
