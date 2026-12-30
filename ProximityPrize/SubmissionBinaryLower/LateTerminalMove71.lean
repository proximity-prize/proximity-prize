import ProximityPrize.SubmissionBinaryLower.ShiftNative73
import ProximityPrize.SubmissionBinaryLower.TerminalCharge69
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.CollectNative68
import ProximityPrize.SubmissionBinaryLower.FourthJetTCharge49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (Px)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
private theorem L7 {D:Mt} (AUr:¬ujH D):
  ((ucu.sK D:ℤ)+3*(D.n3:ℤ)<=289412/\1787065694<((D.Mg:ℤ)-5242874)+3288*((uby.Px (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.sK D:ℤ))\/1000000*((D.Mg:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.Px (D.gj 2)).natDegree:ℤ)<294334364934:=by
 by_cases small:1000000*((D.Mg:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.Px (D.gj 2)).natDegree:ℤ)<294334364934
 .exact Or.inr small
 left
 by_contra A9E
 apply AUr
 unfold ujH
 iterate 16 right
 left
 constructor
 .intro low
  clear * - low A9E
  omega
 .clear * - small
  omega
theorem Jh6 {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (r:K[X]) (h:¬uqt (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)):
  ujH D:=by
 unfold ujH
 iterate 12 right
 unfold uqt at h
 simp only[SV] at h
 by_contra hx
 apply h
 refine ⟨?_,?_,?_⟩
 .by_contra! KG
  apply hx
  left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at KG ⊢
  linarith only[KG]
 .by_contra! KG
  apply hx
  right;left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at KG ⊢
  linarith only[KG]
 constructor
 .constructor
  .intro small A9C w
   by_contra! KG
   apply hx
   right;right;left;left
   refine ⟨?_,?_,?_,?_⟩
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at A9C ⊢;linarith only[A9C]
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at KG ⊢;linarith only[KG]
  .intro small A9C w
   by_contra KG
   simp only [not_and_or,not_or,not_lt] at KG
   apply hx
   right;right;left;right
   refine ⟨?_,?_,?_,?_⟩
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at A9C ⊢;linarith only[A9C]
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   .rcases KG with KG|⟨b1,b2⟩
    .left;apply (Int.cast_le (R:=ℚ)).mp;push_cast at KG ⊢;linarith only[KG]
    .right;constructor
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at b1 ⊢;linarith only[b1]
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at b2 ⊢;linarith only[b2]
 .constructor
  .intro small w
   by_contra! KG
   apply hx
   right;right;right;left;left
   refine ⟨?_,?_,?_⟩
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   .apply (Int.cast_le (R:=ℚ)).mp;push_cast at KG ⊢;linarith only[KG]
  .constructor
   .intro small line76 w
    by_contra! KG
    apply hx
    right;right;right;left;right;left
    refine ⟨?_,?_,?_,?_⟩
    .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
    .apply (Int.cast_le (R:=ℚ)).mp;push_cast at line76 ⊢;linarith only[line76]
    .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
    .apply (Int.cast_le (R:=ℚ)).mp;push_cast at KG ⊢;linarith only[KG]
   .constructor
    .by_contra! h78
     obtain ⟨small,line78,w,low,high⟩:=h78
     apply hx
     right;right;right;left;right;right;left
     refine ⟨?_,?_,?_,?_,?_⟩
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;linarith only[small]
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at line78 ⊢;linarith only[line78]
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at low ⊢;linarith only[low]
     .apply (Int.cast_le (R:=ℚ)).mp;push_cast at high ⊢;linarith only[high]
    .constructor
     .by_contra! h78
      obtain ⟨small,line78,w,low⟩:=h78
      apply hx
      right;right;right;left;right;right;right;left
      refine ⟨?_,?_,?_,?_⟩
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;linarith only[small]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at line78 ⊢;linarith only[line78]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at low ⊢;linarith only[low]
     .by_contra! h78
      obtain ⟨small,line78,w,low⟩:=h78
      apply hx
      right;right;right;left;right;right;right;right
      refine ⟨?_,?_,?_,?_⟩
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;linarith only[small]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at line78 ⊢;linarith only[line78]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w,show 0≤((uiU.Bmr D).card:ℚ) by positivity]
      .apply (Int.cast_le (R:=ℚ)).mp;push_cast at low ⊢;linarith only[low]
theorem Sko [ProximityPrize.SubmissionBinaryLower.ucl.CLh] {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (r:K[X]) (input:AaX A r)
  (On:ABB (udN D)≠0)
  (gate:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (AIb:AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (eft:1000000*((D.Mg:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.Px (D.gj 2)).natDegree:ℤ)<274041000000)
  (qat:1000000*((D.Mg:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.Px (D.gj 2)).natDegree:ℤ)<283415000000)
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ))
  (EIz:1000000000*((D.Mg:ℤ)-5242874)+2246651244*(D.n0:ℤ)+1123188082*(D.n1:ℤ)-1097591944*(D.n3:ℤ)+68343*(ucu.sK D:ℤ)-110896016*((uby.Px (D.gj 2)).natDegree:ℤ)<283637019468858)
  (EZj:1000000000*((D.Mg:ℤ)-5242874)+2223964814*(D.n0:ℤ)+1111842735*(D.n1:ℤ)-1083104381*(D.n3:ℤ)+73460*(ucu.sK D:ℤ)-110696827*((uby.Px (D.gj 2)).natDegree:ℤ)<283350877644621)
  (EZk:1000000000*((D.Mg:ℤ)-5242874)+2189912031*(D.n0:ℤ)+1094808402*(D.n1:ℤ)-1075363045*(D.n3:ℤ)+67521*(ucu.sK D:ℤ)-116731495*((uby.Px (D.gj 2)).natDegree:ℤ)<281893760098114)
  (EZm:1000000000*((D.Mg:ℤ)-5242874)+1745290501*(D.n0:ℤ)+860744369*(D.n1:ℤ)-904078446*(D.n3:ℤ)-22928456*(ucu.sK D:ℤ)-209346728*((uby.Px (D.gj 2)).natDegree:ℤ)<267466372316496)
  (Eto:1000000000*((D.Mg:ℤ)-5242874)+2310488046*(D.n0:ℤ)+1155108769*(D.n1:ℤ)-1107094153*(D.n3:ℤ)+14742103*(ucu.sK D:ℤ)-94208102*((uby.Px (D.gj 2)).natDegree:ℤ)<287995171436508)
  (EZl:1000000000*((D.Mg:ℤ)-5242874)+2301585446*(D.n0:ℤ)+1150674946*(D.n1:ℤ)-1097206117*(D.n3:ℤ)+91574*(ucu.sK D:ℤ)-94301310*((uby.Px (D.gj 2)).natDegree:ℤ)<287909382506373)
  (EZn:1000000000*((D.Mg:ℤ)-5242874)+2383658936*(D.n0:ℤ)+1191724540*(D.n1:ℤ)-1133920972*(D.n3:ℤ)+88614*(ucu.sK D:ℤ)-87274424*((uby.Px (D.gj 2)).natDegree:ℤ)<291000183861883)
  (EZo:1000000000*((D.Mg:ℤ)-5242874)+1997652168*(D.n0:ℤ)+998622254*(D.n1:ℤ)-996276035*(D.n3:ℤ)+26503*(ucu.sK D:ℤ)-154708126*((uby.Px (D.gj 2)).natDegree:ℤ)<274736413400806)
  (EZp:1000000000*((D.Mg:ℤ)-5242874)+2028550398*(D.n0:ℤ)+1014078844*(D.n1:ℤ)-1011340558*(D.n3:ℤ)+31945*(ucu.sK D:ℤ)-149351425*((uby.Px (D.gj 2)).natDegree:ℤ)<275642756071740)
  (DFE:0<=281972834250+(-1000000)*((D.Mg:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (Eai:0<=280249856897+(-1000000)*((D.Mg:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (GY5:(0<=-574241068+1*((D.Mg:ℤ)-5242874)+2122*(D.n0:ℤ)+2122*(D.n1:ℤ)+1952*(D.n3:ℤ)+2074*(ucu.sK D:ℤ)+2973*((uby.Px (D.gj 2)).natDegree:ℤ)\/0<=272311285775519+(-1000000000)*((D.Mg:ℤ)-5242874)+(-1919898428)*(D.n0:ℤ)+(-959314212)*(D.n1:ℤ)+959276640*(D.n3:ℤ)+599884*(ucu.sK D:ℤ)+171411608*((uby.Px (D.gj 2)).natDegree:ℤ)))
  (GY6:(0<=-525949284+1*((D.Mg:ℤ)-5242874)+2090*(D.n0:ℤ)+2090*(D.n1:ℤ)+1928*(D.n3:ℤ)+2040*(ucu.sK D:ℤ)+2963*((uby.Px (D.gj 2)).natDegree:ℤ)\/0<=271778865693273+(-1000000000)*((D.Mg:ℤ)-5242874)+(-1901719224)*(D.n0:ℤ)+(-949727848)*(D.n1:ℤ)+951163660*(D.n3:ℤ)+1565815*(ucu.sK D:ℤ)+175321543*((uby.Px (D.gj 2)).natDegree:ℤ)))
  (EYb:(0<=-1241436141+((D.Mg:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.sK D:ℤ)+2510*((uby.Px (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=288867162649398+(-1000000000)*((D.Mg:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(ucu.sK D:ℤ)+91522917*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (Hac:(0<=-1301186055+((D.Mg:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(ucu.sK D:ℤ)+2622*((uby.Px (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)\/0<=289093055323824+(-1000000000)*((D.Mg:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(ucu.sK D:ℤ)+90825385*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (GSQ:1000000*((D.Mg:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(ucu.sK D:ℤ)-171022*((uby.Px (D.gj 2)).natDegree:ℤ)<272428344348)
  (GUW:1000000*((D.Mg:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.sK D:ℤ)-163876*((uby.Px (D.gj 2)).natDegree:ℤ)<273849043895)
  (Fkr:1000000*((D.Mg:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.Px (D.gj 2)).natDegree:ℤ)+95*(ucu.sK D:ℤ)<286427429033)
  (FkF:(0<=283414097943-1000000*((D.Mg:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((uby.Px (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(ucu.sK D:ℤ)\/0<=-1304178515+2796*((uby.Px (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.sK D:ℤ)\/0<=-1304178516+2795*((uby.Px (D.gj 2)).natDegree:ℤ)+((D.Mg:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.sK D:ℤ)))
  (GST:1000000*((D.Mg:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(ucu.sK D:ℤ)-145541*((uby.Px (D.gj 2)).natDegree:ℤ)<276502747430)
  (FIB:0<=289807212048+(-1000000)*((D.Mg:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ)):
  ujH D\/(A.Akq B=0/\((EXy (SV A B r) ((Px (D.gj 2)).natDegree:ℚ)/\ ¬T60.uoJ A B r) \/(Baz (SV A B r) ((Px (D.gj 2)).natDegree:ℚ)/\ T60.uoJ A B r))):=by
 by_cases h:A.Akq B=0
 .by_cases AiF:uqt (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)
  swap
  .exact Or.inl (Jh6 A B r AiF)
  by_cases obj:C5x (SV A B r) ((Px (D.gj 2)).natDegree:ℚ)
  swap
  .by_cases hp:T60.uoJ A B r
   .exact Or.inr ⟨h,.inr ⟨Ri4 input h Ac6 Rl obj,hp⟩⟩
   exact Or.inr ⟨h,.inl ⟨Rqy input h hp Ac6 Rl AIb AiF obj,hp⟩⟩
  left
  unfold C5x A0H A0G uhL at obj
  simp only[SV] at obj
  unfold ujH
  rcases obj with ACX | AM1 | BNz
  .left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at ACX ⊢
   linarith only[ACX]
  .right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at AM1 ⊢
   linarith only[AM1]
  .iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at BNz ⊢
   linarith only[BNz]
 .left
  have a4:1000000*((D.Mg:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.Px (D.gj 2)).natDegree:ℤ)<287576000000:=by
   have ht:=AIb.AMo
   simp only[SV] at ht
   apply (Int.cast_lt (R:=ℚ)).mp
   push_cast at ht ⊢
   exact ht
  by_cases paid73:ujH D
  .exact paid73
  have hComp:=SSR s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate Ac6 a4 eft qat (L7 paid73) EIz EZj EZk EZm Eto EZl EZn EZo EZp DFE Eai GY5 GY6 EYb Hac GSQ GUW Fkr FkF GST FIB input.Kw input.ADn
  unfold ujH
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] uhB ujD LY
theorem STH
  (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:MY.BXH) (range:t.bound ((2^j:ℕ):ℤ))
  (EOa:t≠.sp)
  (FHy:t=.C9e ->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (K7:¬ FifthJet.ABt.CRY (J.map jK) (e.map jK) root):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let AJi:ℚ:=(D.n1:ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  MY.G1I (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Awz:=Axb JL eL P Q
 let log:=Ou root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have BUG:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<-map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let zV:=ext (KT B.den)
 have AiW:0<H:=by unfold H;positivity
 have EzY:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<-Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  have hg:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT B.den))=_
   rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).Np≠0:=by rw[hg];exact AiW.ne'
  have h0:(data.pointNumbers x m).kU=0:=by
   exact pr.A3N.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
 have Eds:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[Zm,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have Dn4:2*2^j+4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.EOb B bn width j J e lB Zm
  obtain ⟨low,high,ld,_,split⟩:=EOd j hj
  have deg:=A.u0d B j J e lB Zm low high ld split
  rw[deg]
  exact le_max_left _ _
 have Dta:4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans Dn4
 let Y41:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Hm9:0<=Y41:=by clear * - Dta Y41;unfold Y41;omega
 have capsL (i:ℕ):
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+Y41-2*H:=by
  change 4*H*((AFK i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[Dmb,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (M42 A B j J e lB Zm i Dn4)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain ⟨ded72,dn72,yn72,cost72,top72,BTj,top73⟩:=MY.Sdy _
    ((ACN (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (2*H)
    (by clear * - AiW;omega) (by unfold H;clear * - Dn4;omega)
    (fun i=>by simpa only[add_sub_assoc,Y41] using capsL i)
 have FHv:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[lB,Zm,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,oI,jetNZ,jetCap0,jetLocal,jetDiv72,sel,W,Wn,psiEx73,AW3,atW,R2,R2nz,cap20,at2⟩:=
  FifthJet.ABt.uCZU JL eL BUG EzY dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   (Y41-ded72) AiW Eds yn72 cost72 FHv
 obtain ⟨Wg,Wgn,Bkh,atG⟩:=
  (FifthJet.ABt.uCZu JL eL BUG EzY dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-ded72) AiW Eds yn72 cost72 FHv).resolve_left K7
 have DP0:H*Mb oI<=FifthJet.CyG mode (B.den.natDegree:ℤ)
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41 dn72
  unfold Y41
  cases mode<;>simp only[FifthJet.CyG]<;>omega
 have ELx:4*H*Mb R2<=3*(8*(B.den.natDegree:ℤ)+
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41 dn72
  unfold Y41
  omega
 let dp:=ext (KT Qw)
 let dc:=ext (KT MG)
 let ds:=ext (KT tP)
 let ADK:=KT (D.gj 2)
 let ON:Finset L:=((((((AAa dp ∪ (AAa (ext ADK) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ AAa dc) ∪ AAa ds) ∪ (AAa Wg ∪ AAa R2)) ∪ ((AAa W ∪ AAa zV) ∪ (AAa gV ∪ AAa rV))) ∪ (((AAa kV ∪ AAa dV) ∪ (AAa yV ∪ AAa log)) ∪ ((AAa Awz ∪ AAa root) ∪ (uil D ∪ (AAa oI ∪ ui8 D)))))
 have Ccp:AAa ds ⊆ ON:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:Mb ds=(tP.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),AAJ]
 have CHB:AAa dp ⊆ ON:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:Mb dp=(Qw.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),AAJ]
 have CHA:AAa dc ⊆ ON:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:Mb dc=(MG.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),AAJ]
 have DaX:AAa Wg ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have LXU:AAa R2 ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have Dny:AAa W ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have Brm:AAa zV ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have BYw:AAa gV ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have Bfc:AAa rV ⊆ ON:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have Bfb:AAa kV ⊆ ON:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have Bfa:AAa dV ⊆ ON:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have Bfd:AAa yV ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have B4z:AAa log ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have FH0:AAa Awz ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have EGm:AAa root ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have DaY:uil D ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have EW5:AAa oI ⊆ ON:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have GVB:ui8 D ⊆ ON:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp[ON,hx]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (by intro x hx;simp[ON,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (nzK _ D.ucc)]
  exact AAJ _
 have BXJ:∀ x∈ON,
   ((∀(p':ℤ) (d':MY.Ka),MY.ubJ p' H ->MY.TE .g p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))/\
   (((∀(p':ℤ) (d':MY.Ka) (C':ℤ),MY.ubJ p' H ->MY.udV sel p' d' C' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W))/\
   (∀(p':ℤ) (d':MY.Ka) (C' u74:ℤ),MY.ubJ p' H ->MY.uiA sel p' d' C' u74 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+u74*ucl.upo A B x))/\
   ((∀(p':ℤ) (d':MY.Ka) (C' E':ℤ),MY.ubJ p' H ->MY.H9i mode sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x oI))/\
   (mode≠.z ->sel=.skip ->∀(p':ℤ) (d':MY.Ka) (C' E':ℤ),MY.ubJ p' H ->MY.u9u sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x R2)))/\
   (∀(p':ℤ) (d':MY.Ka) (C' E':ℤ),MY.ubJ p' H ->MY.ule mode sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) ((uhB D MG Qw x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x oI))))/\
   (∀ (t':ℤ) (P':MY.Weight) (Q':ℤ),0<=Q' ->MY.ufo t' H ->(t'= -512 ->(B.den.natDegree:ℤ)=0) ->
    P'.V=0 ->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->MY.Fm4 t' MY.ubL P' Q' ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz - |ord x root|)) (H*ord x oI) (ord x zV) (udQ D x)
    (oM D x) (uem D x) (if 0<ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D MG Qw x:ℤ))/\
   (∀ (t':ℤ) (P':MY.Weight) (Q':ℤ),0<=Q' ->MY.ufo t' H ->(t'= -512 ->(B.den.natDegree:ℤ)=0) ->
    P'.V=0 ->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->MY.Eqr t' MY.ubL P' Q' ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz - |ord x root|)) (H*ord x oI) (ord x zV) (udQ D x)
    (oM D x) (uem D x) (if 0<ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((uhB D MG Qw x:ℤ)+4*ord x ds+8*ord x dp)):=by
  intro x _
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  obtain ⟨_,hδ_eq,hv_eq⟩:=AGx.site_values
  rw[hδ_eq,hv_eq]
  have BbE:=uk9 j J Jn x
  have Brx:=uk9 j e en x
  dsimp only at BbE Brx
  rw[<-lB] at BbE
  rw[<-Zm] at Brx
  have AQT:H∣(data.pointNumbers x m).Np:=
   Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
  have Ab2:H∣(data.pointNumbers x m).kU:=
   Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
  have BLB:uf0 j J x=
    (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have Da4:((2 ^ j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have DzP:=IBt x hPn hQn hcopPQ hWn
  have CMI: -H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=DzP.1;nlinarith only[h1,AiW]
  have CMH:ord x root % 2=0 ->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=DzP.2 (by rwa [<-hord_root x]);nlinarith only[h2,AiW]
  have CMh: -2<=ord x Awz - |ord x root|:=by
   rw[hord_root x];exact G2j x BUG hPn hQn hcopPQ hRn
  have BBr:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have CL9:(data.pointNumbers x m).Np=0 ->4∣ord x root ->
    0<=ord x Awz - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).2 hJ0
  have Cim:(data.pointNumbers x m).Np=0 ->ord x root= -1 ->
    -1<=ord x Awz - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact IBs x BUG hPn hQn hcopPQ hRn hJ0 hb
  have COj:4∣ord x root -> -1<=ord x Awz - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).1
  have CRS:(data.pointNumbers x m).Np=H ->0<ord x root ->
    ord x root % 4=1 ->0<=ord x Awz - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at BBr
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact G2k x BUG hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have DgL:FifthJet.Local mode ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x oI):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne',Int.mul_ediv_cancel_left _ AiW.ne']
   exact (jetLocal x).1
  have FLa:0<(data.pointNumbers x m).kU ->0<=ord x oI:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have C1J:FifthJet.ABt.un2 ((data.pointNumbers x m).Np/H)
    ((data.pointNumbers x m).kU/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   rw[BBr,he,Int.mul_ediv_cancel_left _ AiW.ne',Int.mul_ediv_cancel_left _ AiW.ne']
   exact atG x
  have DgP:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.ABt.CG5] at hv
   exact hv
  have Cfx:FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   exact (atW x).1
  have Cch:sel=.WV ->(data.pointNumbers x m).Np/H=0 ->
    0<(data.pointNumbers x m).kU ->min 0 (ord x root)<=ord x W:=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   intro hsel hz0 DFj
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact DFj.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip):
    FifthJet.ABt.D1k ((data.pointNumbers x m).Np/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   exact at2 hm hk x
  have DEQ:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W)/\
     FifthJet.ABt.un2 ((data.pointNumbers x m).Np/H)
       ((data.pointNumbers x m).kU/H) (ord x root) ν (ord x Wg)/\
     (mode≠.z ->sel=.skip ->FifthJet.ABt.D1k ((data.pointNumbers x m).Np/H)
       (ord x root) ν (ord x R2)):=by
   intro CyY hLF hLS
   have hz0:(data.pointNumbers x m).kU=0:=by
    exact pr.A3N.resolve_left CyY.ne'
   obtain ⟨hb0,hνpos,hHν⟩:=
    IDe data j level e en Zm AeR root BFC BG0 rn hr1 x m hz0 hLF hLS
   have D1L:0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast D1L,hHν,?_,?_,?_,?_⟩
   .rw[hord_log x,hb0,abs_zero,sub_zero]
    have UA:=IBu x hWn
    nlinarith only[UA,AiW]
   .rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).1 (Nat.succ_le_of_lt D1L)
   .intro hν4
    rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).2 (by exact_mod_cast hν4)
   .rw[rootPlus hr1 x hb0] at DgL Cfx C1J
    refine ⟨DgL,Cfx,C1J,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have A8T:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=DEQ a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=Jp2 (D:=D) x
  have BtH:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm Kw ADn x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp ->(data.pointNumbers x m).kU=0:=
   fun h=>(EOa h).elim
  constructor
  .constructor
   .intro p' d' OA eligible
    have valid:=eligible.2.2.2
    have ne:(.g:MY.ALz)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
    have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
    obtain ⟨hH,YF,_,_⟩:=BhO j level
    have value:=(AT3 x m kind AGx pr).utj (m:=.g) (S:=ord x Wg) pr
     BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
     hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
     (MY.u33 C1J DgP) (fun _=>Cim) (fun _=>ucl.uy8 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩)
     OA valid
    unfold MY.Ka.AGx at value
    exact value
   .constructor
    .constructor
     .intro p' d' C' OA eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
      have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
      obtain ⟨hH,YF,_,_⟩:=BhO j level
      have value:=(AT3 x m kind AGx pr).uCTW (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
       hH YF (by
        by_cases hj:j<=11
        .left
         exact_mod_cast (show 2^j<=2048 from Nat.pow_le_pow_right (by decide:0<2) hj)
        .right
         exact_mod_cast (show 4096<=2^j from Nat.pow_le_pow_right (by decide:0<2) (by omega:12<=j))) AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
       (MY.u33 C1J DgP) Cim (MY.u0R Cfx.forget Cch)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,AP9,_⟩:=DEQ h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,AP9,MY.u0R aux1 Cch⟩)
       OA valid
      unfold MY.Ka.AGx at value
      exact value
     .intro p' d' C' u74 OA eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
      have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
      obtain ⟨hH,YF,_,_⟩:=BhO j level
      have value:=(AT3 x m kind AGx pr).uCTX (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
       hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
       (MY.u33 C1J DgP) Cim (MY.u0R Cfx.forget Cch)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,AP9,_⟩:=DEQ h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,AP9,MY.u0R aux1 Cch⟩)
       (by rw[ucj];omega) (by rw[ucj];omega)
       (by rw[ucj];omega) OA valid
      unfold MY.Ka.AGx at value
      unfold ucl.upo
      rw[hδ_eq,hv_eq]
      exact value
    .constructor
     .constructor
      .intro p' d' C' E' OA eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
       have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
       obtain ⟨hH,YF,_,_⟩:=BhO j level
       have value:=(AT3 x m kind AGx pr).uA32 (mode:=mode) (DZj:=MY.urn mode) (J:=ord x oI) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
        hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
        (MY.u33 C1J DgP) Cim (MY.u0R Cfx.forget Cch)
        (fun _=>rfl) (by cases mode<;>rfl)
        (MY.MpV (MY.IB3 DgL FLa))
        (by
         intro hd h0 h1
         have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
          change ord x (ext (KT B.den))=_
          rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
         have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at BBr;exact (mul_eq_zero.mp BBr.symm).resolve_left AiW.ne'
         have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
         have dv:=jetDiv72 x hd
         rw[hj,hz,sub_zero,add_zero] at dv
         exact dv)
        (MY.LXZ hH DgL)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,ABP,aux1,AP9,_⟩:=DEQ h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,AP9,MY.u0R aux1 Cch,MY.IB3 ABP FLa⟩)
        OA valid
       unfold MY.Ka.AGx at value
       exact value
      .intro em73 Dtf p' d' C' E' OA eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
       have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
       obtain ⟨hH,YF,_,_⟩:=BhO j level
       have value:=(AT3 x m kind AGx pr).uA32 (mode:=.e) (DZj:=MY.urj) (J:=ord x R2) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
        hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
        (MY.u33 C1J DgP) Cim (MY.u0R Cfx.forget Cch)
        (fun h=>by cases h) rfl
        (MY.S7d (tloc em73 Dtf))
        (fun h=>by cases h) (fun h=>by cases h)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,ABP,aux1,AP9,sk⟩:=DEQ h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,AP9,MY.u0R aux1 Cch,
           MY.M6d (sk em73 Dtf)⟩)
        OA valid
       unfold MY.Ka.AGx at value
       exact value
     .intro p' d' C' E' OA eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
      have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
      obtain ⟨hH,YF,_,_⟩:=BhO j level
      have value:=(AT3 x m kind AGx pr).uCTV (mode:=mode) (J:=ord x oI) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
       hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
       (MY.u33 C1J DgP) Cim (MY.u0R Cfx.forget Cch)
       (MY.MpV (MY.IB3 DgL FLa))
       (by
        intro hd h0 h1
        have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (KT B.den))=_
         rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at BBr;exact (mul_eq_zero.mp BBr.symm).resolve_left AiW.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
        have dv:=jetDiv72 x hd
        rw[hj,hz,sub_zero,add_zero] at dv
        exact dv)
       (by
        intro hsel h0 h1 h2
        have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (KT B.den))=_
         rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at BBr;exact (mul_eq_zero.mp BBr.symm).resolve_left AiW.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
        exact (psiEx73 hsel x).1 hj hz h2)
       (by
        intro hsel md h0 h3
        have hj:(JL.rootMultiplicity x:ℤ)=1:=by
         apply mul_left_cancel₀ AiW.ne'
         rw[mul_one,<-BBr,h0]
        exact (psiEx73 hsel x).2 md hj h3)
       (MY.LXZ hH DgL)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,ABP,aux1,AP9,_⟩:=DEQ h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,AP9,MY.u0R aux1 Cch,MY.IB3 ABP FLa⟩)
       OA valid
      unfold MY.Ka.AGx at value
      exact value
  constructor
  .intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512 ->(data.pointNumbers x m).kU=0:=by
    intro h
    exact G2R x B.den (by exact_mod_cast sp h)
   refine (AT3 x m kind AGx pr).yL.u99 pr j level (ord x root) (H*ord x log)
    (ord x Awz - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x oI) (ord x Wg) P' vz Q' qp val plus rg BtH one (fun eq=>up1 (eq ▸ AGx)) hs zv AQT Ab2 BLB BYz CMI CMH
    CMh CL9 COj CRS (MY.u33 C1J DgP) ?_ (uhB D MG Qw x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 MG Qw x AGx pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512 ->(data.pointNumbers x m).kU=0:=by
   intro h
   exact G2R x B.den (by exact_mod_cast sp h)
  refine (AT3 x m kind AGx pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Awz - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x oI) (ord x Wg) P' vz Q' qp val plus rg BtH one (fun eq=>up1 (eq ▸ AGx)) hs zv AQT Ab2 BLB BYz CMI CMH
   CMh CL9 COj CRS (MY.u33 C1J DgP) ?_ (uhB D MG Qw x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 MG Qw x AGx pr)
   (data.uAV5 p2 q2 r2 MG Qw x AGx pr bn (AT3 x m kind AGx pr).yL)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩
 have CG3:=urE D ON GVB
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 have FHs:=G3K A B j J e Jn lB Zm root rn hRn ON FH0 EGm
 have FFg:Mb log<= -1:=utG rn hdr
 have DaC:H*Mb log<= -H:=by nlinarith only[FFg,AiW]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have Dmc:
   4*(H*(∑ x∈ON,ord x Awz -∑ x∈ON, |ord x root|))<=
    8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<-Finset.sum_sub_distrib]
  simpa only [mul_assoc] using FHs
 have hdZ:Mb zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.ASI),AAJ]
 have FlS:
   H*Mb root=4*((B.den.natDegree:ℤ)+Mb kV -
    (2*Mb dV+Mb yV)+(Mb gV-Mb rV)):=by
  have hx:∀ x∈ON,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D Kw x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x site
   exact u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have eq:=Finset.sum_congr (rfl:ON=ON) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
   yA root ON EGm,yA zV ON Brm,hdZ,
   yA kV ON Bfb,yA dV ON Bfa,
   yA gV ON BYw,yA yV ON Bfd,
   yA rV ON Bfc] using eq
 have H88:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(Mb root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ)))=
   8*(B.den.natDegree:ℤ)+2*Mb (udG p q r)-4*U-4*Mb R:=by
  unfold U
  unfold kV dV yV gV rV at FlS
  linarith only[FlS,H88,Eds,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at Bkh
 rw[mul_assoc] at Bkh
 rw[heq,mul_assoc] at AW3
 have K2:=Bkh
 have K3:=AW3
 obtain ⟨Bkh,AW3⟩:=MY.See (sel:=sel) dn72 K2 K3
 have CXM:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at d
  exact d
 have Ikq:=ucG.Oyd A B j J e Jn en lB Zm CXM ON
 have FKk:4*(B.den.natDegree:ℤ)+2*H<=((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast Dn4
 have Ibh:=MY.RiY t (MG.natDegree:ℤ) (Qw.natDegree:ℤ) (ujD D MG Qw:ℤ) (tP.natDegree:ℤ) H (Mb R) (B.den.natDegree:ℤ)
   (Mb (udG p q r)) U ((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK Cxz DaC Dmc CiY
   Bkh range FKk
   (fun t' P' Q' qp rg sp vz plus val=>by
    have CdW:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[MY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<-Finset.mul_sum,
     yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
     yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
     yA oI ON EW5,yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,hdC,yA dp ON CHB,hdP,
     CG3,BmS,hdZ] at CdW
    rw[hdG,hdY,hdR,hdD] at CdW
    have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
     exact_mod_cast usT D MG Qw ON
    exact CdW.trans (add_le_add_right (mul_le_mul_of_nonneg_left Cjc qp) _))
   (fun t' P' Q' qp rg sp vz plus val=>by
    have CdW:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[MY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<-Finset.mul_sum,
     yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
     yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
     yA oI ON EW5,yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,
     CG3,BmS,hdZ] at CdW
    rw[hdG,hdY,hdR,hdD] at CdW
    have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
     exact_mod_cast usT D MG Qw ON
    have D7B:=add_le_add_left (add_le_add_left Cjc (4*(tP.natDegree:ℤ))) (8*(Qw.natDegree:ℤ))
    exact CdW.trans (add_le_add_right (mul_le_mul_of_nonneg_left D7B qp) _))
 dsimp only
 obtain ⟨mn,dz,dy,dc'⟩:=IDs A B bn width j J e lB Zm ON
 have Aa9:=ucG.usJ A B j J e Jn en lB Zm CXM ON
 have FDh:=ucG.IAq
   (fun f h y=>ucG.uADG.IBZ (algebraMap BF64 _) f h y)
   A B j J e Jn en df lB Zm CXM ON
 have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
  exact_mod_cast usT D MG Qw ON
 have GlS:(∑x∈ON,(uhB D MG Qw x:ℤ))+25*(∑x∈ON,max (2*ord x ds-2) 0)<=
    (ujD D MG Qw:ℤ)+(ukG tP:ℤ):=by
  exact add_le_add Cjc (by rw[Finset.mul_sum];exact Jqg tP tn ON)
 have BF5:=MY.Rh4 GlS (sp:=ucl.uqW A B) (T73:=H*Mb R2) (mode:=mode) (J:=H*Mb oI) (sel:=sel) (W:=H*Mb W) (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ))
  (δ:=(tP.natDegree:ℤ)) (R:=Mb R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))) (S:=H*Mb Wg) Aa9 FDh (by positivity) mn Cxz Dmc dz dy dc'
  (dvd_mul_right _ _) hdK CiY Cjc DaC (by
  simp only[MY.CXC]
  have cast:=(Int.cast_le (R:=ℚ)).mpr Bkh
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.1 p' d' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr AW3
   unfold Y41 at cast
   cases sel<;>simp only[FifthJet.ABt.umu,MY.JiU] at cast ⊢<;>
    push_cast at cast ⊢<;>exact cast) (by
   have K8:=ucG.umB.Mrv A B j J e Jn en lB Zm CXM ON ded72 top72
   have K4:=MY.Siu (sel:=sel) (z:=(B.den.natDegree:ℤ))
     (y:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)) (d:=ded72) K2 K3 ((mul_le_mul_of_nonneg_left (min_le_left H 2048) (by decide:(0:ℤ)<=2)).trans BTj) K8
   push_cast at K4 ⊢
   exact K4) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr jetCap0
   have dn:=(Int.cast_le (R:=ℚ)).mpr dn72
   unfold Y41 at cast
   cases mode<;>simp only[MY.HX9,FifthJet.CyG] at cast ⊢<;>push_cast at cast dn ⊢<;>linarith only[cast,dn]) (by
   have K6:4*(B.den.natDegree:ℤ)+ded72<=((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
    clear * - yn72
    omega
   have L5:=ucG.umB.Mrv A B j J e Jn en lB Zm CXM ON ded72 top72
   have L6:=ucG.umB.SR7 A B j J e Jn en lB Zm CXM ON ded72 BTj K6 cost72 (fun k a=>top73 k (a.imp_right Or.inl))
   have Kj:=ucG.OcI A B j J e Jn en lB Zm CXM ON ded72 top73
   have h73:=MY.SM3 (mode:=mode) BTj K6 K2 jetCap0 (sel:=sel) K3 L5 L6 Kj
   push_cast at h73 ⊢
   exact h73) (by
   have K5:=cap20
   unfold Y41 at K5
   rw [<-mul_assoc]
   clear * - K5 dn72
   omega) (by
   intro em73 Dtf p' d' C' E' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.2.1.2 em73 Dtf p' d' C' E' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA W ON Dny,yA R2 ON LXU,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.2.1.1 p' d' C' E' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA W ON Dny,yA oI ON EW5,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.2.2 p' d' C' E' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA W ON Dny,yA oI ON EW5,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.1.1 p' d' C' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA W ON Dny,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' u74 OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.1.2 p' d' C' u74 OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA W ON Dny,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7,ucl.GAl A B ON BYw] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 rcases Ibh with ⟨YF,AWy⟩|⟨lo,guard⟩
 .left
  rw[show min H 2048=16 by omega] at BF5
  unfold U at AWy BF5
  push_cast at AWy BF5 ⊢
  exact ⟨AWy,BF5⟩
 have levels:=(MY.IAz j H rfl lo).1
 right
 unfold U at BF5 guard
 push_cast at BF5 guard ⊢
 refine ⟨.g,min H 2048,by decide,levels,(fun h=>by cases h),(fun _=>⟨guard,BF5⟩),?_,fun h=>(h rfl).elim⟩
 obtain ⟨_,j',c',x',S',_,LN,MO,total,_⟩:=BF5
 exact ⟨j',c',x',S',LN,MO,total⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.ube
def u9g (G4H:Prop) (db dt back δ Ov:ℚ) (L9:ℕ) (a AEy lU AE7 AEq mY AHD AJi ADw sp:ℚ):Prop:=
  (MY.G1I db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp \/G4H) \/
  MY.uiR .f 16 db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp \/
  (FkT AEy lU AE7 AEq mY AHD AJi ADw a \/
   MY.FEU db dt back δ AEy lU AE7 AEq mY AHD AJi ADw) \/
  MY.uiR .p 16 db dt back δ AEy lU AE7 AEq mY AHD AJi ADw a Ov sp
def H9n (G4H:Prop) (db dt back δ Ov:ℚ) (count:ℕ) (a:ℚ) (x:ℕ ->ℚ):Prop:=
 u9g G4H db dt back δ Ov count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6) (x 23)
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem STD
  (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let AJi:ℚ:=(D.n1:ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  u9g (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) AEy lU AE7 AEq mY AHD AJi ADw (ucl.uqW A B):=by
 have all (t:MY.BXH) (range:t.bound ((2^j:ℕ):ℤ))
   (EOa:t≠.sp)
   (FHy:t=.C9e ->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ)):
   let AEy:ℚ:=Mb R
   let lU:ℚ:=(B.den.natDegree:ℤ)
   let AE7:ℚ:=Mb (udG p q r)
   let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
   let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let AJi:ℚ:=(D.n1:ℤ)
   let ADw:ℚ:=(D.n3:ℤ)
   u9g (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) AEy lU AE7 AEq mY AHD AJi ADw (ucl.uqW A B):=by
  unfold u9g
  by_cases g45:FifthJet.ABt.CRY (J.map jK) (e.map jK) root
  .by_cases s45:FifthJet.ABt.uADh (J.map jK) (e.map jK) root
   .rcases STG
     data MG Qw tP tn cn pn AT3 p0 bn qn p2 q2 r2 Tn norm width Kw ADn j level J e Jn en df lB Zm
     AeR root BFC BG0 hdr hRn t range EOa FHy s45 with hp48|hg48
    .exact Or.inr (Or.inr hp48)
    .exact Or.inl (Or.inl hg48)
   by_cases p73:((2^j:ℕ):ℤ)=128
   .left;right
    intro cut73 GY8 T73 tn73 cn73 pn73 moved73
    have CdF:=(MsG data cut73 GY8 T73 tn73 cn73 pn73 (moved73 data) p0 bn qn p2 q2 r2 Tn norm
     width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hRn t range EOa FHy g45 s45).1 p73
    try dsimp only at CdF
    push_cast at CdF
    rw[ucl.uqq (A:=A) (B:=B) (r:=r),ucl.umx (A:=A) (B:=B) (r:=r),ucl.u5t (A:=A) (B:=B) (r:=r)] at CdF
    exact CdF
   rcases (MsG data MG Qw tP tn cn pn AT3 p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hRn
    t range EOa FHy g45 s45).2 p73 with hp48|hg48
   .exact Or.inr (Or.inl hp48)
   .exact Or.inl (Or.inl hg48)
  exact Or.inl (Or.inl (STH data MG Qw tP tn cn pn AT3 p0 bn qn p2 q2 r2 Tn norm
   width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hRn
   t range EOa FHy g45))
 by_cases hj4:j=4
 .subst j
  exact all .YF (by simp[MY.BXH.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases hj5:j=5
 .subst j
  exact all .h32 (by simp[MY.BXH.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases hj6:j=6
 .subst j
  exact all .h64 (by simp[MY.BXH.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases mid:j<=8
 .have range:MY.BXH.BnX.bound ((2^j:ℕ):ℤ):=by
   have h:j=7\/j=8:=by omega
   rcases h with rfl|rfl<;>simp[MY.BXH.bound]
  exact all _ range (fun h=>by cases h) (fun h=>by cases h)
 have h9:9<=j:=by omega
 have C9e:(512:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:MY.BXH.C9e.bound ((2^j:ℕ):ℤ):=by
  unfold MY.BXH.bound
  exact_mod_cast C9e
 refine all _ range (fun h=>by cases h) ?_
 intro _
 by_cases hj9:j=9
 .left;subst j;norm_num
 right
 have K9:(1024:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10<=j)
 exact_mod_cast K9
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl ubY ucB ubQ
open ufC ube
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4000
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem STB
  (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4))):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  (u9w AEy lU AE7 AEq mY AHD ADw/\
   u9g (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) AEy lU AE7 AEq mY AHD ((D.n1:ℤ):ℚ) ADw (ucl.uqW A B)) \/
  (Ou root≠0/\ Axb (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) \/
  (u9x AEy lU AE7 AEq mY AHD ADw ((D.n1:ℤ):ℚ)/\
   u9y AEy lU AE7 AEq mY AHD ADw/\
   G1T AEy lU AE7 AEq mY AHD ADw/\Ou root=0):=by
 by_cases hdr:Ou root=0
 .exact Or.inr (Or.inr ⟨
   MsD data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr,
   MsF data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr,
   Jpp data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0,hdr⟩)
 .by_cases hR:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  .exact Or.inr (Or.inl ⟨hdr,hR⟩)
  .exact Or.inl ⟨MsE data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hR,
    STD data MG Qw tP tn cn pn AT3 p0 bn qn p2 q2 r2 Tn norm
     width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open ufC
private theorem L8 (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (input:AaX A r)
  (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))):
  let x:=SV A B r
  (ufj x/\url x/\AfX x/\H9n (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) x)\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((uby.Px (D.gj 2)).natDegree:ℚ)\/u9V x ((uby.Px (D.gj 2)).natDegree:ℚ) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw) (tP.natDegree:ℚ))):=by
 have native:=input
 obtain ⟨AeR,cp,rp⟩:=M4U data j j4 e Zm f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩:=input
 have hw:=STB data MG Qw tP tn cn pn AT3 p0 bn qn p2 q2 r2 Tn norm width
  Kw ADn j j4 J e Jn en df lB Zm AeR f cp rp
 let x:=SV A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change (IAC x/\H9n (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) x)\/(Ou f≠0/\ Axb (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(Jil x/\Jim x/\MtH x/\Ou f=0) at hw
 have qeq:Nc x-524288=(x 18-x 19)/2:=by unfold Nc;ring
 change (ufj x/\url x/\AfX x/\H9n (T60.u54 A B r) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) (ukG tP) (uqb.GAG D) (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) x)\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((uby.Px (D.gj 2)).natDegree:ℚ)\/u9V x ((uby.Px (D.gj 2)).natDegree:ℚ) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw) (tP.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 .left
  unfold IAC u9w at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_,?_,?_,ar⟩
  .unfold IAB at hI
   unfold ufj QY LV
   rw[qeq]
   linarith only[hI]
  .unfold url Nc QY LV
   linarith only[cor]
  .exact STC data p0 bn qn p2 q2 r2 Tn norm width Kw ADn
    j j4 J e Jn en df lB Zm AeR f cp rp
 .right
  left
  exact T60.Mxg data native j j4 J e Jn en df lB Zm f hf hII.1 hII.2
 .right
  right
  unfold Jil u9x at hIII
  unfold Jim u9y at h72
  unfold upy uo1 QY LV
  rw[qeq]
  have n1:0<=x 5:=by change 0<=(D.n1:ℚ);positivity
  have n3:0<=x 6:=by change 0<=(D.n3:ℚ);positivity
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   S2c data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩ MG Qw tP cn pn tn AT3
    j j4 J e Jn en df lB Zm f hf hdr⟩
theorem M6N [ProximityPrize.SubmissionBinaryLower.ucl.CLh] (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:∀data:A.AFC B r,um0 data MG Qw tP) (input:AaX A r) (zero:A.Akq B=0) (nb:¬T60.uoJ A B r)
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ))
  (AIb:AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (AiF:uqt (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)):
  C5x (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) \/
   (let x:=SV A B r
    url x/\(MY.AAl x ((uby.Px (D.gj 2)).natDegree:ℚ) (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw) (tP.natDegree:ℚ) (ukG tP) \/T60.u9Z A B r)):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=G3z (A:=A) (B:=B) (r:=r)
 have D10:let x:=SV A B r
        1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Ac6
  simp only[SV]
  push_cast at c ⊢
  exact c
 have Bo9:let x:=SV A B r
        1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Rl
  simp only[SV]
  push_cast at c ⊢
  exact c
 have finish:=CLh.settle rows hz D10 Bo9 AIb AiF
 have even:=SBz rows hz D10 Bo9 AIb AiF (by simp only[SV];positivity)
 obtain ⟨j,J,e,_,Jn,en,_,lB,Zm,df⟩:=A.M4y B input.bn input.width
 rcases T60.LFa data input j J e Jn en lB Zm df with AAO | ⟨j4,f,hf⟩
 .exact Or.inl (finish (AAO.resolve_right nb))
 .rcases L8 data MG Qw tP tn cn pn (AT3 data) input j j4 J e Jn en df lB Zm f hf with h | h | h
  .obtain ⟨ri,cor,le,ar⟩:=h
   unfold H9n u9g at ar
   rcases ar with (g|C1H)|p|(e|near76)|f
   .have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(SV A B r) 8 by simp[SV]] at ag
    exact Or.inr ⟨cor,.inl (.inl (.inl (.inl ⟨ri,le,ag⟩)))⟩
   .exact Or.inr ⟨cor,.inr ⟨ri,le,C1H⟩⟩
   .rw[show ((D.gj 2).natDegree:ℚ)=(SV A B r) 8 by simp[SV]] at p
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inl p⟩))⟩
   .rw[show ((D.gj 2).natDegree:ℚ)=(SV A B r) 8 by simp[SV]] at e
    exact Or.inl (RdZ rows hz D10 Bo9 AIb ri cor le e)
   .exact Or.inr ⟨cor,.inl (.inr near76)⟩
   .rw[show ((D.gj 2).natDegree:ℚ)=(SV A B r) 8 by simp[SV]] at f
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inr f⟩))⟩
  .exact (nb h).elim
  .rcases h with ⟨ri,le,cor,h|h⟩
   .exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inl (.inl (.inl (.inr ⟨ri,le,h⟩)))⟩
end ProximityPrize.SubmissionBinaryLower.ucl
