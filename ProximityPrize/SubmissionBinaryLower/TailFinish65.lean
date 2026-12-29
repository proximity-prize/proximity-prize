import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
noncomputable section
section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
open ubQ.ub2 ucP ubY.ubh ucn
open JetFinish6477
theorem uB72 (hq:q=1\/q=2) (window:ResidualWindow f)
 (short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (cap: ∀ i,f.k i<=3)
 (many:¬Band (f.WF-5242874) (count f.k 0+count f.k 1)
  (exceptionalCount f+count f.k 3) (count f.k 3)):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by clear * - h hq;omega)
 exact (uBPl hq window short41b native gap cap den red).resolve_left many
private theorem tailFromSave2 (t n m v e z:ℤ)
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (he:0<=e) (ht:z<=t)
 (ch:e+3*v<=285962) (guard:2097163+11*v<=7*t+8*(n+m))
 (third:1000000*t+1334532*(n+m)+141921*(e+v)<=341761000000+1049620*v)
 (save:1000000*t+2418280*n+1209020*m-1109267*v-74517*z+33050*e<295234000000):
 1000000*t+2416768*n+1208279*m-1107703*v-74453*z+33295*e<295393000000:=by
 clear * - hn hm hv he ht ch guard third save
 omega
theorem uDhk {u₀ u₁:I->K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap: ∀ i,d.D.k i<=3):
 (tags47 d.D).card<=exceptionalCount f+count f.k 3:=by
 exact ubQ.ub2.uDhl d cap
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D/\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)/\
 1000*cost D+1300*(2*D.n0+D.n1)<=318339000+1197*D.n3/\D.gj 1≠0/\
 1000*cost D+1278*(2*D.n0+D.n1)<=317345000+1210*D.n3
theorem uCiC (hq:q=1\/q=2) (window:ResidualWindow f)
 (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
 (s:ubh d.D) (ab:uAYD s):
 FamilyPayment u₀ u₁ q S P Az (uhT q)\/ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 have shB:=short41b
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at shB
 norm_num[wY] at shB
 apply or_iff_not_imp_left.mpr
 intro unpaid
 have fresh:=(FuG hq window plane tight42 native gap cap den red).resolve_left unpaid
 have saved:=(uBPl hq window (by clear * - shB wl;omega) native gap cap den red).resolve_right unpaid
 have hn:=Int.natCast_nonneg (count f.k 0)
 have hm:=Int.natCast_nonneg (count f.k 1)
 have hv:=Int.natCast_nonneg (count f.k 3)
 have he:=Int.natCast_nonneg (exceptionalCount f)
 have hz:=Int.natCast_nonneg den.natDegree
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=529398:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=285962:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=322017000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=426756:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card<=95320:=by clear * - cb threeCount;omega
 have guard:2097163+11*(count f.k 3:ℤ)<=7*((f.WF:ℤ)-5242874)+8*((count f.k 0:ℤ)+count f.k 1):=by
  clear * - wu wl;omega
 have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=317345000+1210*(count f.k 3:ℤ):=by
  clear * - shB wl;omega
 rcases save1OrPass q hq _ _ _ _ _ _ hn hm hv he hz ce cb guard fresh with pass|⟨fail,proj⟩
 ·exact (unpaid (finishTicket (save1.plan.pay save1.valid save1.priceWitness hq (save1.priced q hq)
   f window cap upper cf den red S P Az native gap pass) (by decide))).elim
 have direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<294571006716:=by
  by_contra! row
  have pass:=Direct76.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh row
  exact unpaid (finishTicket (Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<301158345376:=by
  by_contra! row
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh row
  exact unpaid (finishTicket (HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<441195186362:=by
  by_contra! row
  have pass:=Tag76.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh guard row
  exact unpaid (finishTicket (Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have price:6*((f.WF:ℤ)-5242874)+8*((count f.k 0:ℤ)+count f.k 1)+exceptionalCount f-5*(count f.k 3:ℤ)<2097166:=by
  rcases nzOrPass q hq _ _ _ _ _ _ hn hm hv he hz ce fail proj tagRow76 with price|alt|pass
  ·exact price
  ·exact (unpaid (finishTicket (tagAlt21.pay hq f window cap upper cf den red S P Az native gap alt) (by decide))).elim
  ·exact (unpaid (finishTicket (save3.plan.pay save3.valid save3.priceWitness hq (save3.priced q hq)
    f window cap upper cf den red S P Az native gap pass) (by decide))).elim
 have deriv:t.C0.derivative=0:=by
  apply t.deriv_zero
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
  norm_num[wY]
  clear * - price tight wl;omega
 by_cases sm:uAZU d.D
 ·exact ⟨t,deriv,ng,up,sh,mid,sm⟩
 exfalso
 have raw2:1000000*((f.WF:ℤ)-5242874)+2418280*(count f.k 0:ℤ)+1209020*(count f.k 1:ℤ)-1109267*(count f.k 3:ℤ)-74517*(den.natDegree:ℤ)+33050*(exceptionalCount f:ℤ)<295234000000:=by
  by_contra! row
  have pass:=u51.uBjV q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh row
  exact unpaid (finishTicket (u51.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have small0:=tailFromSave2 _ _ _ _ _ _ hn hm hv he ce cb guard
  (by have third:=saved.2.2;clear * - third wl;omega) raw2
 have small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<301276355165:=by
  by_contra! row
  have pass:=uAY0.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh row
  exact unpaid (finishTicket (uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have fin:1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<298266541879:=by
  by_contra! row
  have pass:=uAY1.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce fresh row
  exact unpaid (finishTicket (uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1148640*(count f.k 1:ℤ)-
  1098530*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287028*1000000:=by
  by_contra! row
  have pass:=uAQ0.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce csh small0 row
  exact unpaid (finishTicket (uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 have uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
  1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287506*1000000:=by
  by_contra! row
  have pass:=MuAb75.cross_pass q hq _ _ _ _ _ _ hn hm hv he hz ca cb cc cd ce csh small0 row
  exact unpaid (finishTicket (MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass) (by decide))
 apply sm
 refine ⟨short41b,?_⟩
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable]
 have hit:((tags47 d.D).card:ℤ)<=(exceptionalCount f:ℤ)+count f.k 3:=by exact_mod_cast tight
 exact ⟨by clear * - hit small0;omega,by clear * - hit small1;omega,by clear * - hit fin;omega,
  uzP,uz75,by clear * - hit hotRow75;omega,by clear * - hit tagRow76;omega,by clear * - hit direct76;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65
