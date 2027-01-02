import ProximityPrize.SubmissionBinaryLower.ShiftNative73
import ProximityPrize.SubmissionBinaryLower.TerminalCharge69
import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.CollectNative68
import ProximityPrize.SubmissionBinaryLower.FourthJetTCharge49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open sY (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
private theorem nTW {D:kA} (aMR:¬ujH D):
  ((Ef.HV D:ℤ)+3*(D.n3:ℤ)<=299639/\1787079676<((D.W_F:ℤ)-5242874)+3288*((sY.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(Ef.HV D:ℤ))\/1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((sY.denominator (D.gj 2)).natDegree:ℤ)<296004287051:=by
 by_cases small:1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((sY.denominator (D.gj 2)).natDegree:ℤ)<296004287051
 ·exact Or.inr small
 left
 by_contra unpaid
 apply aMR
 unfold ujH
 iterate 16 right
 left
 constructor
 ·intro low
  clear*-low unpaid
  omega
 ·clear*-small
  omega
theorem eeE {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:K[X]) (h:¬uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)):
  ujH D:=by
 unfold ujH
 iterate 12 right
 unfold uqt at h
 simp only[pU] at h
 by_contra hx
 apply h
 refine⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
 ·by_contra! jR
  apply hx
  left;right;left
  obtain⟨a9,b9⟩:=jR
  constructor
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
 ·by_contra! jR
  apply hx
  left;right;right;left
  obtain⟨a9,b9⟩:=jR
  constructor
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
 ·by_contra! jR
  apply hx
  left;right;right;right;left
  obtain⟨a9,b9,a8,b8⟩:=jR
  refine⟨?_,?_,?_,?_⟩
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a8 ⊢;linarith only[a8]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b8 ⊢;linarith only[b8]
 ·by_contra! jR
  apply hx
  left;right;right;right;right;left
  obtain⟨a9,b9,a8,b8⟩:=jR
  refine⟨?_,?_,?_,?_⟩
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a8 ⊢;linarith only[a8]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b8 ⊢;linarith only[b8]
 ·by_contra! jR
  apply hx
  left;right;right;right;right;right
  obtain⟨a9,b9⟩:=jR
  constructor
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
 ·by_contra! jR
  apply hx
  left;left
  apply(Int.cast_le (R:=ℚ)).mp
  push_cast at jR ⊢
  linarith only[jR]
 ·by_contra! jR
  apply hx
  right;left
  apply(Int.cast_le (R:=ℚ)).mp
  push_cast at jR ⊢
  linarith only[jR]
 constructor
 ·constructor
  ·intro small aqt w
   by_contra! jR
   apply hx
   right;right;left;left
   refine⟨?_,?_,?_,?_⟩
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at aqt ⊢;linarith only[aqt]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at jR ⊢;linarith only[jR]
  ·intro small aqt w
   by_contra jR
   simp only [not_and_or,not_or,not_lt] at jR
   apply hx
   right;right;left;right
   refine⟨?_,?_,?_,?_⟩
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at aqt ⊢;linarith only[aqt]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·rcases jR with jR|⟨b1,b2⟩
    ·left;apply(Int.cast_le (R:=ℚ)).mp;push_cast at jR ⊢;linarith only[jR]
    ·right;constructor
     ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b1 ⊢;linarith only[b1]
     ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at b2 ⊢;linarith only[b2]
 ·constructor
  ·intro small w
   by_contra! jR
   apply hx
   right;right;right;left;left
   refine⟨?_,?_,?_⟩
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at jR ⊢;linarith only[jR]
  ·intro small line76 w
   by_contra! jR
   apply hx
   right;right;right;left;right
   refine⟨?_,?_,?_,?_⟩
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at line76 ⊢;linarith only[line76]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at jR ⊢;linarith only[jR]
theorem mmg [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:K[X]) (input:aeF A r)
  (On:Hj (St D)≠0)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (extra65:Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (eft:1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((sY.denominator (D.gj 2)).natDegree:ℤ)<275145000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((sY.denominator (D.gj 2)).natDegree:ℤ)<284139000000)
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (cxL:0<=283268068882+(-1000000)*((D.W_F:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (uADBB:0<=281506349797+(-1000000)*((D.W_F:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (upper249:0<=434716+(-1)*((D.W_F:ℤ)-5242874))
  (tight249:0<=324779000+(-1000)*((D.W_F:ℤ)-5242874)+(-1317)*(D.n0:ℤ)+(-1317)*(D.n1:ℤ)+1145*(D.n3:ℤ))
  (cbx:(0<=-623107029+(-5992)*(D.n3:ℤ)+2694*((sY.denominator (D.gj 2)).natDegree:ℤ)+2366*(D.n0:ℤ)+2366*(D.n1:ℤ)\/0<=2835008429226+(-10000000)*((D.W_F:ℤ)-5242874)+10671644*(D.n3:ℤ)+1152919*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-21859579)*(D.n0:ℤ)+(-10928086)*(D.n1:ℤ)))
  (cap249:0<=299639+(-1)*(Ef.HV D:ℤ)+(-3)*(D.n3:ℤ))
  (SP9001:(0<=(-900385874)+5031*((D.W_F:ℤ)-5242874)+2644*(D.n3:ℤ)+4042*(Ef.HV D:ℤ)\/0<=(-6037201)+4042*(Ef.HV D:ℤ)\/0<=288913282089961-1000000000*((D.W_F:ℤ)-5242874)-2337121664*(D.n0:ℤ)-1168479172*(D.n1:ℤ)+1139983169*(D.n3:ℤ)+113296026*(Ef.HV D:ℤ)+102698115*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (SP9002:(0<=(-1155390593)+3280*((D.W_F:ℤ)-5242874)+5404*(D.n3:ℤ)+126*(Ef.HV D:ℤ)\/0<=(-20061409)+126*(Ef.HV D:ℤ)\/0<=306618607974773-1000000000*((D.W_F:ℤ)-5242874)-2515587737*(D.n0:ℤ)-1257721869*(D.n1:ℤ)+1097925405*(D.n3:ℤ)-7185745*(Ef.HV D:ℤ)+59042735*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x7:(0<=-977008066+1*((D.W_F:ℤ)-5242874)+2436*(D.n0:ℤ)+2436*(D.n1:ℤ)+2258*(D.n3:ℤ)+2380*(Ef.HV D:ℤ)+3157*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=274323443949974+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1950552863)*(D.n0:ℤ)+(-975076301)*(D.n1:ℤ)+974036704*(D.n3:ℤ)+(-215508)*(Ef.HV D:ℤ)+164736147*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x68:(0<=-616021680+1*((D.W_F:ℤ)-5242874)+2118*(D.n0:ℤ)+2118*(D.n1:ℤ)+212*(D.n3:ℤ)+1532*(Ef.HV D:ℤ)+2983*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=289674825700990+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2338121353)*(D.n0:ℤ)+(-1168950990)*(D.n1:ℤ)+1125027497*(D.n3:ℤ)+(-14279069)*(Ef.HV D:ℤ)+95513410*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x249:(0<=-89028+1*(Ef.HV D:ℤ)\/0<=-1305294098+1*((D.W_F:ℤ)-5242874)+2592*(D.n0:ℤ)+2592*(D.n1:ℤ)+(-200)*(D.n3:ℤ)+1650*(Ef.HV D:ℤ)+3385*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=293018401297996+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2399704450)*(D.n0:ℤ)+(-1199765389)*(D.n1:ℤ)+1151716762*(D.n3:ℤ)+(-15768989)*(Ef.HV D:ℤ)+89533873*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pcH182:(0<=-1241436141+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(Ef.HV D:ℤ)+2510*((sY.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=290366629674787+(-1000000000)*((D.W_F:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(Ef.HV D:ℤ)+91522917*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (pcH205:(0<=-1301186055+((D.W_F:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(Ef.HV D:ℤ)+2622*((sY.denominator (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)\/0<=290601564504560+(-1000000000)*((D.W_F:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(Ef.HV D:ℤ)+90825385*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (eighthPrice:1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(Ef.HV D:ℤ)-171022*((sY.denominator (D.gj 2)).natDegree:ℤ)<273493363308)
  (eighthEF:1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(Ef.HV D:ℤ)-163876*((sY.denominator (D.gj 2)).natDegree:ℤ)<274945385020)
  (nqFourPrice:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((sY.denominator (D.gj 2)).natDegree:ℤ)+95*(Ef.HV D:ℤ)<287865304889)
  (nqNonflatPrice:(0<=284764316085-1000000*((D.W_F:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((sY.denominator (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(Ef.HV D:ℤ)\/0<=-1304178515+2796*((sY.denominator (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)\/0<=-1304178516+2795*((sY.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)))
  (haRootPrice:1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(Ef.HV D:ℤ)-145541*((sY.denominator (D.gj 2)).natDegree:ℤ)<277663951756)
  (pcH212:0<=291073285075+(-1000000)*((D.W_F:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ)):
  ujH D\/(A.ag5 B=0/\((bP7 (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ) /\ ¬T60.uoJ A B r)\/(axw (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\T60.uoJ A B r))):=by
 by_cases h:A.ag5 B=0
 ·by_cases e8gate:uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (eeE A B r e8gate)
  by_cases obj:a8B (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·by_cases hp:T60.uoJ A B r
   ·exact Or.inr ⟨h,.inr ⟨liC input h short39 tight42 obj,hp⟩⟩
   exact Or.inr ⟨h,.inl ⟨lsf input h hp short39 tight42 extra65 e8gate obj,hp⟩⟩
  left
  unfold a8B akU akT uhL at obj
  simp only[pU] at obj
  unfold ujH
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply(Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((sY.denominator (D.gj 2)).natDegree:ℤ)<288648000000:=by
   have ht:=extra65.crossFour68
   simp only[pU] at ht
   apply(Int.cast_lt (R:=ℚ)).mp
   push_cast at ht ⊢
   exact ht
  by_cases paid73:ujH D
  ·exact paid73
  have hComp:=l5s s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 a4 (by have ht:=extra65.bhL;simp only[pU] at ht;apply (Int.cast_lt (R:=ℚ)).mp;push_cast at ht ⊢;exact ht) (by have ht:=extra65.aM3;simp only[pU] at ht;apply (Int.cast_lt (R:=ℚ)).mp;push_cast at ht ⊢;exact ht) (by have ht:=extra65.a2c;simp only[pU] at ht;apply (Int.cast_lt (R:=ℚ)).mp;push_cast at ht ⊢;exact ht) (by have ht:=extra65.aLp;simp only[pU] at ht;apply (Int.cast_lt (R:=ℚ)).mp;push_cast at ht ⊢;exact ht) eft qat (nTW paid73) cxL uADBB upper249 tight249 cbx cap249 SP9001 SP9002 pl77x7 pl77x68 pl77x249 pcH182 pcH205 eighthPrice eighthEF nqFourPrice nqNonflatPrice haRootPrice pcH212 input.cap input.aij
  unfold ujH
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
open Polynomial ubl lY Fl ubQ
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
private lemma nzK (f:K[X]) (h:f≠0):ji f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
attribute [local irreducible] uhB ujD jF
theorem l6m
  (data:A.OR B r) (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:um0 data jS OY T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:ajD (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:jY.asN) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (nonzero45:¬ Gj.KO.aS9 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  jY.dg8 (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU Qk nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (aWX D jS OY T₀):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=ajD JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let zV:=ext (ji B.den)
 have hHpos:0<H:=by unfold H;positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<- Polynomial.map_mul,derivative_map]
  exact(Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp
  have hg:(data.Em x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji (A.tA B)))=_
   rw[gPow,map_pow,map_pow,tI x (lift _ (nzK _ Jn)),LD]
  have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji B.den))=_
   rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
  rw[hx,mul_one] at hg
  have nz:(data.Em x m).secondNumerator≠0:=by rw[hg];exact hHpos.ne'
  have h0:(data.Em x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.co3 B bn width j J e gPow dPow
  obtain⟨low,high,ld,_,split⟩:=cpa j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=Y41:=by clear*-minY Y41;unfold Y41;omega
 let drop79:=min (4*2^j) ((Kr (C A.eta) B.num B.den).natDegree-4*B.den.natDegree)
 have l79:2*2^j<=drop79:=by unfold drop79;clear*-minY43;omega
 have h79:drop79<=4*2^j:=min_le_left _ _
 have bound79:drop79+4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree:=by
  unfold drop79;clear*-minY43;omega
 have alt79:Y41<=(drop79:ℤ)\/4*min H 2048<=(drop79:ℤ):=by
  unfold Y41 H drop79;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+Y41-(drop79:ℤ):=by
  change 4*H*((Ny i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[bcN,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (fUw A B j J e gPow dPow i drop79 h79 bound79)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain⟨ded72,dn72,yn72,cost72,top72,save79,top73⟩:=jY.hWg _
    ((Kr (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (drop79:ℤ)
    (by positivity) (by clear*-bound79;omega)
    (fun i=>by simpa only[add_sub_assoc,Y41] using capsL i)
 have extra72:2*H<=ded72:=by unfold H;clear*-l79 save79;omega
 have more79:Y41<=ded72\/4*min H 2048<=ded72:=by clear*-alt79 save79;omega
 have hdeg39:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2^j)
  clear*-dg
  omega
 obtain⟨mode,LS,jetNZ,jetCap0,jetLocal,jetDiv72,sel,W,Wn,psiEx73,ad6,atW,R2,R2nz,cap20,at2⟩ :=
  Gj.KO.l4Z JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39
 obtain⟨Wg,Wgn,capG,atG⟩ :=
  (Gj.KO.l5o JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39).resolve_left nonzero45
 have jetCap:H*jO LS<=Gj.a6f mode (B.den.natDegree:ℤ)
   ((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear*-mode Y41 dn72
  unfold Y41
  cases mode<;>simp only[Gj.a6f]<;>omega
 have c5T:4*H*jO R2<=3*(8*(B.den.natDegree:ℤ)+
   ((Kr (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear*-Y41 dn72
  unfold Y41
  omega
 let dp:=ext (ji OY)
 let dc:=ext (ji jS)
 let ds:=ext (ji T₀)
 let alW:=ji (D.gj 2)
 let GA:Finset L:=((((((HQ dp∪(HQ (ext alW)∪((D.gj 2).map jK).roots.toFinset))∪HQ dc)∪HQ ds)∪(HQ Wg∪HQ R2))∪((HQ W∪HQ zV)∪(HQ gV∪HQ rV)))∪(((HQ kV∪HQ dV)∪(HQ yV∪HQ log))∪((HQ Rexpr∪HQ root)∪(uil D∪(HQ LS∪ui8 D)))))
 have hsub_ds:HQ ds⊆GA:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:jO ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:HQ dp⊆GA:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:jO dp=(OY.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:HQ dc⊆GA:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:jO dc=(jS.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:HQ Wg⊆GA:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:HQ R2⊆GA:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:HQ W⊆GA:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:HQ zV⊆GA:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:HQ gV⊆GA:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:HQ rV⊆GA:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:HQ kV⊆GA:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:HQ dV⊆GA:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:HQ yV⊆GA:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:HQ log⊆GA:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:HQ Rexpr⊆GA:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:HQ root⊆GA:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D⊆GA:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:HQ LS⊆GA:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D⊆GA:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:HQ (ext alW)⊆GA:=by intro x hx;simp[GA,hx]
 let odd (x:L):=ord x (ext alW)%2
 have osum:(∑ x∈GA,odd x)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV GA (by intro x hx;simp[GA,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,alW]
  rw[LD];omega
 have asum:(∑ x∈GA,ord x (ext alW))=((D.gj 2).natDegree:ℤ):=by
  rw[Fh (ext alW) GA sa,uec jK alW (nzK _ D.GV)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈GA,
   (((∀(p':ℤ) (d':jY.jA),jY.ubJ p' H->jY.oU .g p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) /\
    (∀(p':ℤ) (d':jY.jA) (c79:ℤ),jY.ubJ p' H->jY.aSr .g p' d' c79 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+c79*jY.a87 (TN D x) (uhB D jS OY x) (2*ord x ds))) /\
   (((∀(p':ℤ) (d':jY.jA) (C':ℤ),jY.ubJ p' H->jY.LF sel p' d' C' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)) /\
   (∀(p':ℤ) (d':jY.jA) (C' u74:ℤ),jY.ubJ p' H->jY.uiA sel p' d' C' u74 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+u74*ucl.upo A B x)) /\
   ((∀(p':ℤ) (d':jY.jA) (C' E':ℤ),jY.ubJ p' H->jY.ec1 mode sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x LS)) /\
   (mode≠.z->sel=.skip -> ∀(p':ℤ) (d':jY.jA) (C' E':ℤ),jY.ubJ p' H->jY.u9u sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x R2))) /\
   (∀(p':ℤ) (d':jY.jA) (C' E':ℤ),jY.ubJ p' H->jY.ule mode sel p' d' C' E' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) ((uhB D jS OY x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x LS)))) /\
   (∀ (t':ℤ) (P':jY.Weight) (Q':ℤ),0<=Q'->jY.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->jY.cvq t' jY.ubL P' Q' ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x LS) (ord x zV) (PA D x)
    (Fb D x) (TN D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D jS OY x:ℤ)) /\
   (∀ (t':ℤ) (P':jY.Weight) (Q':ℤ),0<=Q'->jY.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->jY.b0W t' jY.ubL P' Q' ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x LS) (ord x zV) (PA D x)
    (Fb D x) (TN D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((uhB D jS OY x:ℤ)+4*ord x ds+8*ord x dp)):=by
  intro x _
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp
  obtain⟨_,hδ_eq,hv_eq⟩:=Sp.aiF
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.Em x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.Em x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=efw x hPn hQn hcopPQ hWn
  have hΛ_lo:-H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [<- hord_root x]);nlinarith only[h2,hHpos]
  have hh_lo:-2<=ord x Rexpr - |ord x root|:=by
   rw[hord_root x];exact diH x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.Em x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji (A.tA B)))=_
   rw[gPow,map_pow,map_pow,tI x (lift _ (nzK _ Jn)),LD]
  have hh_unit:(data.Em x m).secondNumerator=0->4∣ord x root ->
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.Em x m).secondNumerator=0->ord x root=-1 ->
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hb ⊢
   exact efu x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root -> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.Em x m).secondNumerator=H->0<ord x root ->
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact diI x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:Gj.Local mode ((data.Em x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x LS):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(jetLocal x).1
  have poleJ:0<(data.Em x m).secondDenominator->0<=ord x LS:=by
   intro hx
   apply(jetLocal x).2
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:Gj.KO.un2 ((data.Em x m).secondNumerator/H)
    ((data.Em x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(Gj.finite x).add rn one_ne_zero hr1
   rw[Gj.KO.aO1] at hv
   exact hv
  have wloc:Gj.KO.upE sel ((data.Em x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(atW x).1
  have strongPole:sel=.psi->(data.Em x m).secondNumerator/H=0 ->
    0<(data.Em x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine(atW x).2 hsel hz0 ?_
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    Gj.KO.bAo ((data.Em x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.Em x m).secondNumerator ->
    0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
     ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
     (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) ->
    0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
     (data.Em x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
       ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
       (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
      ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
       (data.Em x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     Gj.Local mode ((data.Em x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x LS) /\
     Gj.KO.upE sel ((data.Em x m).secondNumerator/H) (ord x root) ν (ord x W) /\
     Gj.KO.un2 ((data.Em x m).secondNumerator/H)
       ((data.Em x m).secondDenominator/H) (ord x root) ν (ord x Wg) /\
     (mode≠.z->sel=.skip->Gj.KO.bAo ((data.Em x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.Em x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain⟨hb0,hνpos,hHν⟩ :=
    ehJ data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=efy x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have hnear:0<(data.Em x m).secondNumerator ->
    0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
     ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
     (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) ->
    0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
     (data.Em x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
       ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
       (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
      ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
       (data.Em x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     Gj.Local mode ((data.Em x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x LS) /\
     Gj.KO.upE sel ((data.Em x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=fui (D:=D) x
  have one0:0<=TN D x:=by unfold TN;split<;>decide
  have hs:=data.bYq A B p0 bn qn p2 q2 r2 Tn norm cap aij x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp->(data.Em x m).secondDenominator=0 :=
   fun h=>(tnsp h).elim
  constructor
  ·constructor
   ·constructor
    .intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have ne:(.g:jY.TU)≠.even:=by decide
     rw[ite_eq_right ne] at valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).utj (m:=.g) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.u33 gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold jY.jA.Sp at value
     exact value
    .intro p' d' c79 lev eligible
     have valid:=eligible.2.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).eC6 (m:=.g) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.u33 gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold jY.jA.Sp at value
     exact value
   ·constructor
    ·constructor
     ·intro p' d' C' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
      have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
      obtain⟨hH,Cl,_,_⟩:=ayb j level
      have value:=(as4 x m kind Sp pr).l04 (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
       hH Cl (by
        by_cases hj:j<=11
        ·left
         exact_mod_cast (show 2^j<=2048 from Nat.pow_le_pow_right (by decide:0<2) hj)
        ·right
         exact_mod_cast (show 4096<=2^j from Nat.pow_le_pow_right (by decide:0<2) (by omega:12<=j))) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (jY.u33 gloc lowg) hh_pole (jY.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact⟨w,z,wt,jt,yt,xt,uv,fresh,jY.u0R aux1 strongPole⟩)
       lev valid
      unfold jY.jA.Sp at value
      exact value
     ·intro p' d' C' u74 lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
      have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
      obtain⟨hH,Cl,_,_⟩:=ayb j level
      have value:=(as4 x m kind Sp pr).l05 (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
       hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (jY.u33 gloc lowg) hh_pole (jY.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact⟨w,z,wt,jt,yt,xt,uv,fresh,jY.u0R aux1 strongPole⟩)
       (by rw[LD];omega) (by rw[LD];omega)
       (by rw[LD];omega) lev valid
      unfold jY.jA.Sp at value
      unfold ucl.upo
      rw[hδ_eq,hv_eq]
      exact value
    ·constructor
     ·constructor
      ·intro p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
       have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
       obtain⟨hH,Cl,_,_⟩:=ayb j level
       have value:=(as4 x m kind Sp pr).hzA (mode:=mode) (profile73:=jY.urn mode) (J:=ord x LS) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
        hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (jY.u33 gloc lowg) hh_pole (jY.u0R wloc.forget strongPole)
        (fun _=>rfl) (by cases mode<;>rfl)
        (jY.hyQ (jY.ef3 jloc poleJ))
        (by
         intro hd h0 h1
         have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
          change ord x (ext (ji B.den))=_
          rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
         have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact(mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
         have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
         have dv:=jetDiv72 x hd
         rw[hj,hz,sub_zero,add_zero] at dv
         exact dv)
        (jY.gac hH jloc)
        (by
         intro h1 h2 h3
         obtain⟨w,z,wt,jt,yt,xt,uv,aao,aux1,fresh,_⟩:=hnearAll h1 h2 h3
         exact⟨w,z,wt,jt,yt,xt,uv,fresh,jY.u0R aux1 strongPole,jY.ef3 aao poleJ⟩)
        lev valid
       unfold jY.jA.Sp at value
       exact value
      ·intro em73 sk73 p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
       have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
       obtain⟨hH,Cl,_,_⟩:=ayb j level
       have value:=(as4 x m kind Sp pr).hzA (mode:=.e) (profile73:=jY.urj) (J:=ord x R2) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
        hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (jY.u33 gloc lowg) hh_pole (jY.u0R wloc.forget strongPole)
        (fun h=>by cases h) rfl
        (jY.m0T (tloc em73 sk73))
        (fun h=>by cases h) (fun h=>by cases h)
        (by
         intro h1 h2 h3
         obtain⟨w,z,wt,jt,yt,xt,uv,aao,aux1,fresh,sk⟩:=hnearAll h1 h2 h3
         exact⟨w,z,wt,jt,yt,xt,uv,fresh,jY.u0R aux1 strongPole,
           jY.hTZ (sk em73 sk73)⟩)
        lev valid
       unfold jY.jA.Sp at value
       exact value
     ·intro p' d' C' E' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
      have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
      obtain⟨hH,Cl,_,_⟩:=ayb j level
      have value:=(as4 x m kind Sp pr).l03 (mode:=mode) (J:=ord x LS) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
       hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (jY.u33 gloc lowg) hh_pole (jY.u0R wloc.forget strongPole)
       (jY.hyQ (jY.ef3 jloc poleJ))
       (by
        intro hd h0 h1
        have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (ji B.den))=_
         rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact(mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        have dv:=jetDiv72 x hd
        rw[hj,hz,sub_zero,add_zero] at dv
        exact dv)
       (by
        intro hsel h0 h1 h2
        have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (ji B.den))=_
         rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact(mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        exact(psiEx73 hsel x).1 hj hz h2)
       (by
        intro hsel md h0 h3
        have hj:(JL.rootMultiplicity x:ℤ)=1:=by
         apply mul_left_cancel₀ hHpos.ne'
         rw[mul_one,<-hJmult,h0]
        exact(psiEx73 hsel x).2 md hj h3)
       (jY.gac hH jloc)
       (by
        intro h1 h2 h3
        obtain⟨w,z,wt,jt,yt,xt,uv,aao,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact⟨w,z,wt,jt,yt,xt,uv,fresh,jY.u0R aux1 strongPole,jY.ef3 aao poleJ⟩)
       lev valid
      unfold jY.jA.Sp at value
      exact value
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512->(data.Em x m).secondDenominator=0:=by
    intro h
    exact dh6 x B.den (by exact_mod_cast sp h)
   refine(as4 x m kind Sp pr).QZ.u99 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (TN D x)
    (ord x LS) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq=>up1 (eq ▸ Sp)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (jY.u33 gloc lowg) ?_ (uhB D jS OY x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 jS OY x Sp pr)
   intro h1 h2 h3
   obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
   exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512->(data.Em x m).secondDenominator=0:=by
   intro h
   exact dh6 x B.den (by exact_mod_cast sp h)
  refine(as4 x m kind Sp pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (TN D x)
   (ord x LS) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq=>up1 (eq ▸ Sp)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (jY.u33 gloc lowg) ?_ (uhB D jS OY x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 jS OY x Sp pr)
   (data.egz p2 q2 r2 jS OY x Sp pr bn (as4 x m kind Sp pr).QZ)
  intro h1 h2 h3
  obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=urE D GA hsub_one
 have hth_sum:=uo9 D cap GA hsub_th
 have hlow_sum:=umP D GA
 have hc_cap:=u09 A B j J e Jn en df gPow dPow GA
 have hR_cap:=di9 A B j J e Jn gPow dPow root rn hRn GA hsub_R hsub_root
 have hlog_deg:jO log <=-1:=utG rn hdr
 have hlog_le0:H*jO log <=-H:=by nlinarith only[hlog_deg,hHpos]
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈GA,ord x Rexpr - ∑ x∈GA, |ord x root|)) <=
    8*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:jO zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.abU),spatialDegree_algebraMap]
 have hroot_sum :
   H*jO root=4*((B.den.natDegree:ℤ)+jO kV -
    (2*jO dV+jO yV)+(jO gV-jO rV)):=by
  have hx:∀ x∈GA,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain⟨kind,site⟩:=ujT D cap x
   obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:GA=GA) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
   Fh root GA hsub_root,Fh zV GA hsub_z,hdZ,
   Fh kV GA hsub_k,Fh dV GA hsub_d,
   Fh gV GA hsub_g,Fh yV GA hsub_y,
   Fh rV GA hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(jO root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*jO (PE p q r)-4*U-4*jO R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capG
 rw[mul_assoc] at capG
 rw[heq,mul_assoc] at ad6
 have capG72:=capG
 have capW72:=ad6
 obtain⟨capG,ad6⟩:=jY.mfr (sel:=sel) dn72 capG72 capW72
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=DE.i41 A B j J e Jn en gPow dPow num43 GA
 have min43:4*(B.den.natDegree:ℤ)+2*H<=((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 have additional:=jY.lh1 t (jS.natDegree:ℤ) (OY.natDegree:ℤ) (ujD D jS OY:ℤ) (T₀.natDegree:ℤ) H (jO R) (B.den.natDegree:ℤ)
   (jO (PE p q r)) U ((Kr (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz plus val=>by
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[jY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
     Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
     Fh LS GA hsub_jet,Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,hdC,Fh dp GA hsub_dp,hdP,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by
     exact_mod_cast usT D jS OY GA
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz plus val=>by
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[jY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
     Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
     Fh LS GA hsub_jet,Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by
     exact_mod_cast usT D jS OY GA
    have gOo:=add_le_add_left (add_le_add_left rec49 (4*(T₀.natDegree:ℤ))) (8*(OY.natDegree:ℤ))
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left gOo qp) _))
 dsimp only
 obtain⟨mn,dz,dy,dc'⟩:=ehZ A B bn width j J e gPow dPow GA
 have aKA:=DE.usJ A B j J e Jn en gPow dPow num43 GA
 have extraFlat71:=DE.eea
   (fun f h y=>DE.ece.eeO (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 GA
 have rec49:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by
  exact_mod_cast usT D jS OY GA
 have bsum:(∑x∈GA,(uhB D jS OY x:ℤ))+25*(∑x∈GA,max (2*ord x ds-2) 0)<=
    (ujD D jS OY:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact fuJ T₀ tn GA)
 have claim:=jY.lhg bsum (sp:=ucl.uqW A B) (heavy:=(aWX D jS OY T₀:ℤ)) (T73:=H*jO R2) (mode:=mode) (J:=H*jO LS) (sel:=sel) (W:=H*jO W) (db:=(jS.natDegree:ℤ)) (dt:=(OY.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=jO R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((sY.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*jO Wg) aKA extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[jY.aNE]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.1.1 p' d' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' c79 lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.1.2 p' d' c79 lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[eor D jS OY T₀ tn GA hsub_one] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr ad6
   unfold Y41 at cast
   cases sel<;>simp only[Gj.KO.umu,jY.fmr] at cast ⊢<;>
    push_cast at cast ⊢<;>exact cast) (by
   have cases72:=DE.umB.flg A B j J e Jn en gPow dPow num43 GA ded72 top72
   have bill72:=jY.mjA (sel:=sel) (z:=(B.den.natDegree:ℤ))
     (y:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)) (d:=ded72) capG72 capW72 ((mul_le_mul_of_nonneg_left (min_le_left H 2048) (by decide:(0:ℤ)<=2)).trans extra72) (fun h=>(cases72 h).1) more79
     (DE.umB.izn A B j J e Jn en gPow dPow num43 GA ded72 (fun k ok=>top72 k (.inl ok)))
   push_cast at bill72 ⊢
   exact bill72) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr jetCap0
   have dn:=(Int.cast_le (R:=ℚ)).mpr dn72
   unfold Y41 at cast
   cases mode<;>simp only[jY.dEc,Gj.a6f] at cast ⊢<;>push_cast at cast dn ⊢<;>linarith only[cast,dn]) (by
   have low73:4*(B.den.natDegree:ℤ)+ded72<=((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
    clear*-yn72
    omega
   have val64:=DE.umB.flg A B j J e Jn en gPow dPow num43 GA ded72 top72
   have val73:=DE.umB.l44 A B j J e Jn en gPow dPow num43 GA ded72 extra72 low73 cost72 (fun k ok=>top73 k (by omega))
   have val32:=DE.fNN A B j J e Jn en gPow dPow num43 GA ded72 top73
   have val88:=DE.umB.new88 A B j J e Jn en df gPow dPow num43 GA ded72 extra72 low73 cost72 (fun k ok=>top72 k (.inl ok)) more79
   have h73:=jY.lYU (mode:=mode) extra72 low73 capG72 jetCap0 (sel:=sel) capW72 (fun h=>by
     have gr:=grid81 A B bn width j J e gPow dPow ded72 more79 h
     exact ⟨cashCr81 j J e GA hJnL henL dfL cost72,gr.1,gr.2,(val64 h).2⟩) (fun h=>(val64 h).1) val73 val88 val32
   refine⟨?_,?_⟩
   ·push_cast at h73 ⊢
    exact h73
   have more:=DE.izs A B j J e Jn en df gPow dPow num43 GA
   dsimp only at more
   unfold jY.dAZ
   push_cast at more ⊢
   exact more) (by
   have htrial:=cap20
   unfold Y41 at htrial
   rw [<- mul_assoc]
   clear*-htrial dn72
   omega) (by
   intro em73 sk73 p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.2.1.2 em73 sk73 p' d' C' E' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh W GA hsub_W,Fh R2 GA hsub_2,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.2.1.1 p' d' C' E' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh W GA hsub_W,Fh LS GA hsub_jet,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.2.2 p' d' C' E' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh W GA hsub_W,Fh LS GA hsub_jet,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.1.1 p' d' C' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh W GA hsub_W,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' u74 lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.1.2 p' d' C' u74 lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh W GA hsub_W,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.cMj A B GA hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 rcases additional with ⟨Cl,aot⟩|⟨lo,guard⟩
 ·left
  rw[show min H 2048=16 by omega] at claim
  unfold U at aot claim
  push_cast at aot claim ⊢
  exact⟨aot,claim⟩
 have levels:=(jY.eei j H rfl lo).1
 right
 unfold U at claim guard
 push_cast at claim guard ⊢
 refine⟨.g,min H 2048,by decide,levels,(fun h=>by cases h),(fun _=>⟨guard,claim⟩),?_,fun h=>(h rfl).elim⟩
 obtain⟨_,j',c',x',S',_,band,kO,⟨total,_⟩,_⟩:=claim
 exact⟨j',c',x',S',band,kO,total⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
end UnitGroupOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.jZ
def u9g (k3H:Prop) (db dt back δ lI:ℚ) (_count:ℕ) (a degR zDen degK degU Qk nLow nOne nThree sp heavy:ℚ):Prop :=
  (jY.dg8 db dt back δ degR zDen degK degU Qk nLow nOne nThree a lI sp heavy\/k3H) \/
  jY.uiR .f 16 db dt back δ degR zDen degK degU Qk nLow nOne nThree a lI sp heavy \/
  (cr5 degR zDen degK degU Qk nLow nOne nThree a \/
   jY.cb3 db dt back δ degR zDen degK degU Qk nLow nOne nThree) \/
  jY.uiR .p 16 db dt back δ degR zDen degK degU Qk nLow nOne nThree a lI sp heavy
def ec5 (k3H:Prop) (db dt back δ lI:ℚ) (count:ℕ) (a:ℚ) (x:ℕ->ℚ) (heavy:ℚ):Prop :=
 u9g k3H db dt back δ lI count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6) (x 23) heavy
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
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
attribute [local irreducible] jF
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
theorem l6i
  (data:A.OR B r) (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:um0 data jS OY T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:ajD (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9g (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU Qk nLow nOne nThree (ucl.uqW A B) (aWX D jS OY T₀):=by
 have all (t:jY.asN) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ)) :
   let degR:ℚ:=jO R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=jO (PE p q r)
   let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   u9g (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU Qk nLow nOne nThree (ucl.uqW A B) (aWX D jS OY T₀):=by
  unfold u9g
  by_cases g45:Gj.KO.aS9 (J.map jK) (e.map jK) root
  ·by_cases s45:Gj.KO.dhr (J.map jK) (e.map jK) root
   ·rcases l6l
     data jS OY T₀ tn cn pn as4 p0 bn qn p2 q2 r2 Tn norm width cap aij j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48)
    ·exact Or.inl (Or.inl hg48)
   by_cases p73:((2^j:ℕ):ℤ)=128
   ·left;right
    intro cut73 pole73 T73 tn73 cn73 pn73 moved73
    have bWO:=(hCf data cut73 pole73 T73 tn73 cn73 pn73 (moved73 data) p0 bn qn p2 q2 r2 Tn norm
     width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn t range tnsp hrange g45 s45).1 p73
    try dsimp only at bWO
    push_cast at bWO
    rw[ucl.uqq (A:=A) (B:=B) (r:=r),ucl.umx (A:=A) (B:=B) (r:=r),ucl.u5t (A:=A) (B:=B) (r:=r)] at bWO
    exact bWO
   rcases(hCf data jS OY T₀ tn cn pn as4 p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45).2 p73 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl (Or.inl hg48)
  exact Or.inl (Or.inl (l6m data jS OY T₀ tn cn pn as4 p0 bn qn p2 q2 r2 Tn norm
   width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45))
 by_cases hj4:j=4
 ·subst j
  exact all .Cl (by simp[jY.asN.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .Si (by simp[jY.asN.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[jY.asN.bound]) (fun h=>by cases h) (fun h=>by cases h)
 by_cases mid:j<=8
 ·have range:jY.asN.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7\/j=8:=by omega
   rcases h with rfl|rfl<;>simp[jY.asN.bound]
  exact all _ range (fun h=>by cases h) (fun h=>by cases h)
 have h9:9<=j:=by omega
 have h512:(512:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:jY.asN.h512.bound ((2^j:ℕ):ℤ):=by
  unfold jY.asN.bound
  exact_mod_cast h512
 refine all _ range (fun h=>by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left;subst j;norm_num
 right
 have h1024:(1024:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10<=j)
 exact_mod_cast h1024
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl lY Fl ubQ
open ufC jZ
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
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
theorem l6f
  (data:A.OR B r) (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:um0 data jS OY T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))) :
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (u9w degR zDen degK degU Qk nLow nThree /\
   u9g (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU Qk nLow ((D.n1:ℤ):ℚ) nThree (ucl.uqW A B) (aWX D jS OY T₀)) \/
  (rationalDerivative root≠0/\ajD (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) \/
  (u9x degR zDen degK degU Qk nLow nThree ((D.n1:ℤ):ℚ) /\
   u9y degR zDen degK degU Qk nLow nThree /\
   dhq degR zDen degK degU Qk nLow nThree/\rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   hCb data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   hCe data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   fue data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:ajD (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl ⟨hCd data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    l6i data jS OY T₀ tn cn pn as4 p0 bn qn p2 q2 r2 Tn norm
     width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open jZ u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open ufC
private theorem nUc (data:A.OR B r) (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:um0 data jS OY T₀) (input:aeF A r)
  (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=pU A B r
  (ufj x/\url x/\afU x/\ec5 (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) x (aWX D jS OY T₀))\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((sY.denominator (D.gj 2)).natDegree:ℚ)\/u9V x ((sY.denominator (D.gj 2)).natDegree:ℚ) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY) (T₀.natDegree:ℚ))):=by
 have native:=input
 obtain⟨C₄,cp,rp⟩:=hRp data j j4 e dPow f hf
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩:=input
 have hw:=l6f data jS OY T₀ tn cn pn as4 p0 bn qn p2 q2 r2 Tn norm width
  cap aij j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=pU A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change (edu x/\ec5 (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) x (aWX D jS OY T₀))\/(rationalDerivative f≠0/\ajD (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(fmP x/\fmQ x/\hEw x/\rationalDerivative f=0) at hw
 have qeq:kH x-524288=(x 18-x 19)/2:=by unfold kH;ring
 change (ufj x/\url x/\afU x/\ec5 (T60.u54 A B r) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.cLM D) (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) x (aWX D jS OY T₀))\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((sY.denominator (D.gj 2)).natDegree:ℚ)\/u9V x ((sY.denominator (D.gj 2)).natDegree:ℚ) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold edu u9w at hI
  obtain⟨hI,cor⟩:=hI
  refine⟨?_, ?_, ?_,ar⟩
  ·unfold edt at hI
   unfold ufj nJ jH
   rw[qeq]
   linarith only[hI]
  ·unfold url kH nJ jH
   linarith only[cor]
  ·exact l6g data p0 bn qn p2 q2 r2 Tn norm width cap aij
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  exact T60.hJw data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·right
  right
  unfold fmP u9x at hIII
  unfold fmQ u9y at h72
  unfold upy uo1 nJ jH
  rw[qeq]
  have n1:0<=x 5:=by change 0<=(D.n1:ℚ);positivity
  have n3:0<=x 6:=by change 0<=(D.n3:ℚ);positivity
  exact⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   mLJ data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩ jS OY T₀ cn pn tn as4
    j j4 J e Jn en df gPow dPow f hf hdr⟩
theorem hTH [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:∀data:A.OR B r,um0 data jS OY T₀) (input:aeF A r) (zero:A.ag5 B=0) (nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (extra65:Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)) :
  a8B (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ) \/
   (let x:=pU A B r
    url x/\(jY.eyZ x ((sY.denominator (D.gj 2)).natDegree:ℚ) (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY) (T₀.natDegree:ℚ) (ukG T₀) (aWX D jS OY T₀)\/T60.u9Z A B r)):=by
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=djF (A:=A) (B:=B) (r:=r)
 have hshort:let x:=pU A B r
        1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[pU]
  push_cast at c ⊢
  exact c
 have htight:let x:=pU A B r
        1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[pU]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz hshort htight extra65 e8gate
 have even:=lMY rows hz hshort htight extra65 e8gate (by simp only[pU];positivity)
 obtain⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.hR3 B input.bn input.width
 rcases T60.enU ExpenseProof69.balanced81 data input j J e Jn en gPow dPow df with OZ | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (OZ.resolve_right nb))
 ·rcases nUc data jS OY T₀ tn cn pn (as4 data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain⟨ri,cor,le,ar⟩:=h
   unfold ec5 u9g at ar
   rcases ar with (g|fast)|p|(e|near76)|f
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(pU A B r) 8 by simp[pU]] at ag
    exact Or.inr ⟨cor,.inl (.inl (.inl (.inl ⟨ri,le,ag⟩)))⟩
   ·exact Or.inr ⟨cor,.inr ⟨ri,le,fast⟩⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(pU A B r) 8 by simp[pU]] at p
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inl p⟩))⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(pU A B r) 8 by simp[pU]] at e
    exact Or.inl (lbB rows hz hshort htight extra65 ri cor le e)
   ·exact Or.inr ⟨cor,.inl (.inr near76)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(pU A B r) 8 by simp[pU]] at f
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inr f⟩))⟩
  ·exact(nb h).elim
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inl (.inl (.inl (.inr ⟨ri,le,h⟩)))⟩
end ProximityPrize.SubmissionBinaryLower.ucl
