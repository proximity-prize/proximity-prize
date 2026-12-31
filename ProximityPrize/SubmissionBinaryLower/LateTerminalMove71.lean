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
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
private theorem uCR4 {D:ubN} (miss:¬ujH D):
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤292844∧1788184254<((D.W_F:ℤ)-5242874)+3288*((uby.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.nativeExceptional D:ℤ))∨1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<294888234316:=by
 by_cases small:1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<294888234316
 ·exact Or.inr small
 left
 by_contra unpaid
 apply miss
 unfold ujH
 iterate 16 right
 left
 constructor
 ·intro low
  clear * - low unpaid
  omega
 ·clear * - small
  omega

theorem uATH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (h:¬uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  ujH D:=by
 unfold ujH
 iterate 12 right
 unfold uqt at h
 simp only[terminalCoordinates] at h
 by_contra hx
 apply h
 refine ⟨?_,?_,?_,?_⟩
 ·by_contra! bad
  apply hx
  left;right
  obtain ⟨a9,b9⟩:=bad
  constructor
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at a9 ⊢;linarith only[a9]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at b9 ⊢;linarith only[b9]
 ·by_contra! bad
  apply hx
  left;left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 ·by_contra! bad
  apply hx
  right;left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 constructor
 ·constructor
  ·intro small line73 w
   by_contra! bad
   apply hx
   right;right;left;left
   refine ⟨?_,?_,?_,?_⟩
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at line73 ⊢;linarith only[line73]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
  ·intro small line73 w
   by_contra bad
   simp only [not_and_or, not_or, not_lt] at bad
   apply hx
   right;right;left;right
   refine ⟨?_,?_,?_,?_⟩
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at line73 ⊢;linarith only[line73]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·rcases bad with bad|⟨b1,b2⟩
    ·left;apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
    ·right;constructor
     ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at b1 ⊢;linarith only[b1]
     ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at b2 ⊢;linarith only[b2]
 ·constructor
  ·intro small w
   by_contra! bad
   apply hx
   right;right;right;left;left
   refine ⟨?_,?_,?_⟩
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
  ·intro small line76 w
   by_contra! bad
   apply hx
   right;right;right;left;right
   refine ⟨?_,?_,?_,?_⟩
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at line76 ⊢;linarith only[line76]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
   ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
theorem uDKf [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (udN D)≠0)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<335856001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤319566000+1197*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (eft:1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.denominator (D.gj 2)).natDegree:ℤ)<274400000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)<283247000000)
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤323375000+1145*(D.n3:ℤ))
  (rear77:0≤282397204272+(-1000000)*((D.W_F:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (uADBB:0≤280660626090+(-1000000)*((D.W_F:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (upper249:0≤430661+(-1)*((D.W_F:ℤ)-5242874))
  (tight249:0≤323375000+(-1000)*((D.W_F:ℤ)-5242874)+(-1317)*(D.n0:ℤ)+(-1317)*(D.n1:ℤ)+1145*(D.n3:ℤ))
  (paired145002:(0≤-623725749+(-5992)*(D.n3:ℤ)+2694*((uby.denominator (D.gj 2)).natDegree:ℤ)+2366*(D.n0:ℤ)+2366*(D.n1:ℤ)∨0≤2826222384141+(-10000000)*((D.W_F:ℤ)-5242874)+10671644*(D.n3:ℤ)+1152919*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-21859579)*(D.n0:ℤ)+(-10928086)*(D.n1:ℤ)))
  (cap249:0≤292844+(-1)*(ucu.nativeExceptional D:ℤ)+(-3)*(D.n3:ℤ))
  (pl77x0:(0≤-277927578+1*((D.W_F:ℤ)-5242874)+2042*(D.n0:ℤ)+2042*(D.n1:ℤ)+1904*(D.n3:ℤ)+1992*(ucu.nativeExceptional D:ℤ)+3107*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤271072203754802+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1869103988)*(D.n0:ℤ)+(-931772192)*(D.n1:ℤ)+939230618*(D.n3:ℤ)+4885543*(ucu.nativeExceptional D:ℤ)+184405349*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x7:(0≤-977508386+1*((D.W_F:ℤ)-5242874)+2436*(D.n0:ℤ)+2436*(D.n1:ℤ)+2258*(D.n3:ℤ)+2380*(ucu.nativeExceptional D:ℤ)+3157*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273592393453083+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1950552863)*(D.n0:ℤ)+(-975076301)*(D.n1:ℤ)+974036704*(D.n3:ℤ)+(-215508)*(ucu.nativeExceptional D:ℤ)+164736147*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x8:(0≤-486111670+1*((D.W_F:ℤ)-5242874)+2188*(D.n0:ℤ)+2188*(D.n1:ℤ)+2014*(D.n3:ℤ)+2134*(ucu.nativeExceptional D:ℤ)+3141*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272879761549003+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1926868606)*(D.n0:ℤ)+(-962969645)*(D.n1:ℤ)+962526767*(D.n3:ℤ)+281591*(ucu.nativeExceptional D:ℤ)+169635392*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x9:(0≤-518126858+1*((D.W_F:ℤ)-5242874)+2202*(D.n0:ℤ)+2202*(D.n1:ℤ)+2034*(D.n3:ℤ)+2148*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272955956505185+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1929544903)*(D.n0:ℤ)+(-964350178)*(D.n1:ℤ)+963810619*(D.n3:ℤ)+201241*(ucu.nativeExceptional D:ℤ)+169125709*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x10:(0≤-550142050+1*((D.W_F:ℤ)-5242874)+2218*(D.n0:ℤ)+2218*(D.n1:ℤ)+2054*(D.n3:ℤ)+2164*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273014904017441+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1931384842)*(D.n0:ℤ)+(-965301921)*(D.n1:ℤ)+964684612*(D.n3:ℤ)+138813*(ucu.nativeExceptional D:ℤ)+168689623*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x11:(0≤-582542052+1*((D.W_F:ℤ)-5242874)+2234*(D.n0:ℤ)+2234*(D.n1:ℤ)+2074*(D.n3:ℤ)+2178*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273059267035935+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1932761676)*(D.n0:ℤ)+(-966012712)*(D.n1:ℤ)+965342009*(D.n3:ℤ)+93479*(ucu.nativeExceptional D:ℤ)+168364012*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x12:(0≤-614942054+1*((D.W_F:ℤ)-5242874)+2250*(D.n0:ℤ)+2250*(D.n1:ℤ)+2092*(D.n3:ℤ)+2194*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273103559114047+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1934135515)*(D.n0:ℤ)+(-966720646)*(D.n1:ℤ)+966001271*(D.n3:ℤ)+52285*(ucu.nativeExceptional D:ℤ)+168039675*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x13:(0≤-647726866+1*((D.W_F:ℤ)-5242874)+2266*(D.n0:ℤ)+2266*(D.n1:ℤ)+2110*(D.n3:ℤ)+2210*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273133285052198+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1935049937)*(D.n0:ℤ)+(-967191193)*(D.n1:ℤ)+966441638*(D.n3:ℤ)+26167*(ucu.nativeExceptional D:ℤ)+167824144*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x19:(0≤-543291884+1*((D.W_F:ℤ)-5242874)+2310*(D.n0:ℤ)+2310*(D.n1:ℤ)+882*(D.n3:ℤ)+2310*(ucu.nativeExceptional D:ℤ)+3303*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤283010414358388+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2222937275)*(D.n0:ℤ)+(-1111345124)*(D.n1:ℤ)+1089491204*(D.n3:ℤ)+(-31488)*(ucu.nativeExceptional D:ℤ)+115035732*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x25:(0≤-538964044+1*((D.W_F:ℤ)-5242874)+2140*(D.n0:ℤ)+2140*(D.n1:ℤ)+700*(D.n3:ℤ)+1732*(ucu.nativeExceptional D:ℤ)+3027*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤283913794095802+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2241355542)*(D.n0:ℤ)+(-1120549717)*(D.n1:ℤ)+1094964864*(D.n3:ℤ)+(-8194900)*(ucu.nativeExceptional D:ℤ)+111349325*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x52:(0≤-654251426+1*((D.W_F:ℤ)-5242874)+2196*(D.n0:ℤ)+2196*(D.n1:ℤ)+974*(D.n3:ℤ)+1786*(ucu.nativeExceptional D:ℤ)+2955*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤282732199576594+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2201020261)*(D.n0:ℤ)+(-1100374281)*(D.n1:ℤ)+1076296586*(D.n3:ℤ)+(-7885082)*(ucu.nativeExceptional D:ℤ)+115083820*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x59:(0≤-798395700+1*((D.W_F:ℤ)-5242874)+2258*(D.n0:ℤ)+2258*(D.n1:ℤ)+1122*(D.n3:ℤ)+1756*(ucu.nativeExceptional D:ℤ)+2889*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤284681508841294+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2230276583)*(D.n0:ℤ)+(-1115010179)*(D.n1:ℤ)+1083476745*(D.n3:ℤ)+(-11349363)*(ucu.nativeExceptional D:ℤ)+107142127*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x60:(0≤-709953080+1*((D.W_F:ℤ)-5242874)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)+1128*(D.n3:ℤ)+1876*(ucu.nativeExceptional D:ℤ)+2933*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤280882366793440+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2143011384)*(D.n0:ℤ)+(-1071358683)*(D.n1:ℤ)+1052359609*(D.n3:ℤ)+(-6174305)*(ucu.nativeExceptional D:ℤ)+123000089*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x61:(0≤-746689924+1*((D.W_F:ℤ)-5242874)+2260*(D.n0:ℤ)+2260*(D.n1:ℤ)+1172*(D.n3:ℤ)+1832*(ucu.nativeExceptional D:ℤ)+2935*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤282764913196120+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2188363215)*(D.n0:ℤ)+(-1094045871)*(D.n1:ℤ)+1069002651*(D.n3:ℤ)+(-8558174)*(ucu.nativeExceptional D:ℤ)+114751988*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x68:(0≤-616871600+1*((D.W_F:ℤ)-5242874)+2118*(D.n0:ℤ)+2118*(D.n1:ℤ)+212*(D.n3:ℤ)+1532*(ucu.nativeExceptional D:ℤ)+2983*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤288674982665413+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2338121353)*(D.n0:ℤ)+(-1168950990)*(D.n1:ℤ)+1125027497*(D.n3:ℤ)+(-14279069)*(ucu.nativeExceptional D:ℤ)+95513410*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x74:(0≤-1063088114+1*((D.W_F:ℤ)-5242874)+2460*(D.n0:ℤ)+2460*(D.n1:ℤ)+2248*(D.n3:ℤ)+2384*(ucu.nativeExceptional D:ℤ)+3073*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273490065233891+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1932336968)*(D.n0:ℤ)+(-965947493)*(D.n1:ℤ)+964477957*(D.n3:ℤ)+(-355677)*(ucu.nativeExceptional D:ℤ)+164121894*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x75:(0≤-739700642+1*((D.W_F:ℤ)-5242874)+2274*(D.n0:ℤ)+2274*(D.n1:ℤ)+1798*(D.n3:ℤ)+2070*(ucu.nativeExceptional D:ℤ)+3029*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤277112271107249+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2054665295)*(D.n0:ℤ)+(-1027166288)*(D.n1:ℤ)+1020847703*(D.n3:ℤ)+(-2096074)*(ucu.nativeExceptional D:ℤ)+142374954*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x80:(0≤-704946452+1*((D.W_F:ℤ)-5242874)+2274*(D.n0:ℤ)+2274*(D.n1:ℤ)+2098*(D.n3:ℤ)+2222*(ucu.nativeExceptional D:ℤ)+3121*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273189585565606+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1939339876)*(D.n0:ℤ)+(-969345248)*(D.n1:ℤ)+968688723*(D.n3:ℤ)+37887*(ucu.nativeExceptional D:ℤ)+167939386*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x99:(0≤-519074261+1615*((D.W_F:ℤ)-5242874)+6460*(D.n0:ℤ)+3230*(D.n1:ℤ)+(-3230)*(D.n3:ℤ)+411*(ucu.nativeExceptional D:ℤ)∨0≤-1083812814+1*((D.W_F:ℤ)-5242874)+2630*(D.n0:ℤ)+2630*(D.n1:ℤ)+144*(D.n3:ℤ)+1808*(ucu.nativeExceptional D:ℤ)+3229*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤288636125343060+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2302834761)*(D.n0:ℤ)+(-1151316435)*(D.n1:ℤ)+1095584569*(D.n3:ℤ)+(-18418100)*(ucu.nativeExceptional D:ℤ)+93522902*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x170:(0≤-508046205+1562*((D.W_F:ℤ)-5242874)+6248*(D.n0:ℤ)+3124*(D.n1:ℤ)+(-3124)*(D.n3:ℤ)+359*(ucu.nativeExceptional D:ℤ)∨0≤-953012884+1*((D.W_F:ℤ)-5242874)+2500*(D.n0:ℤ)+2500*(D.n1:ℤ)+356*(D.n3:ℤ)+1782*(ucu.nativeExceptional D:ℤ)+3123*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤287139146539342+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2274573382)*(D.n0:ℤ)+(-1137175776)*(D.n1:ℤ)+1089388613*(D.n3:ℤ)+(-15775520)*(ucu.nativeExceptional D:ℤ)+98334883*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x195:(0≤-61122974+193*((D.W_F:ℤ)-5242874)+772*(D.n0:ℤ)+386*(D.n1:ℤ)+(-386)*(D.n3:ℤ)+8*(ucu.nativeExceptional D:ℤ)∨0≤-665445496+1*((D.W_F:ℤ)-5242874)+2266*(D.n0:ℤ)+2266*(D.n1:ℤ)+1966*(D.n3:ℤ)+2138*(ucu.nativeExceptional D:ℤ)+3087*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275116963838767+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1995370400)*(D.n0:ℤ)+(-997504410)*(D.n1:ℤ)+994659420*(D.n3:ℤ)+(-860885)*(ucu.nativeExceptional D:ℤ)+154078173*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x197:(0≤-489799637+1555*((D.W_F:ℤ)-5242874)+6220*(D.n0:ℤ)+3110*(D.n1:ℤ)+(-3110)*(D.n3:ℤ)+72*(ucu.nativeExceptional D:ℤ)∨0≤-426946746+1*((D.W_F:ℤ)-5242874)+2156*(D.n0:ℤ)+2156*(D.n1:ℤ)+1850*(D.n3:ℤ)+2012*(ucu.nativeExceptional D:ℤ)+3109*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275697549131435+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2018395741)*(D.n0:ℤ)+(-1009021070)*(D.n1:ℤ)+1005780126*(D.n3:ℤ)+(-1045512)*(ucu.nativeExceptional D:ℤ)+150899570*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x198:(0≤-488886400+1563*((D.W_F:ℤ)-5242874)+6252*(D.n0:ℤ)+3126*(D.n1:ℤ)+(-3126)*(D.n3:ℤ)+59*(ucu.nativeExceptional D:ℤ)∨0≤-409939184+1*((D.W_F:ℤ)-5242874)+2160*(D.n0:ℤ)+2160*(D.n1:ℤ)+1822*(D.n3:ℤ)+2042*(ucu.nativeExceptional D:ℤ)+3125*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤274969528700285+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1993801819)*(D.n0:ℤ)+(-996719712)*(D.n1:ℤ)+994132365*(D.n3:ℤ)+(-732243)*(ucu.nativeExceptional D:ℤ)+155199821*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x199:(0≤-54160064+173*((D.W_F:ℤ)-5242874)+692*(D.n0:ℤ)+346*(D.n1:ℤ)+(-346)*(D.n3:ℤ)+7*(ucu.nativeExceptional D:ℤ)∨0≤-386831884+1*((D.W_F:ℤ)-5242874)+2140*(D.n0:ℤ)+2140*(D.n1:ℤ)+1756*(D.n3:ℤ)+2014*(ucu.nativeExceptional D:ℤ)+3113*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275216251519011+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2002524443)*(D.n0:ℤ)+(-1001081800)*(D.n1:ℤ)+998201277*(D.n3:ℤ)+(-825553)*(ucu.nativeExceptional D:ℤ)+153749309*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x200:(0≤-487718101+1557*((D.W_F:ℤ)-5242874)+6228*(D.n0:ℤ)+3114*(D.n1:ℤ)+(-3114)*(D.n3:ℤ)+65*(ucu.nativeExceptional D:ℤ)∨0≤-376220962+1*((D.W_F:ℤ)-5242874)+2134*(D.n0:ℤ)+2134*(D.n1:ℤ)+1734*(D.n3:ℤ)+2004*(ucu.nativeExceptional D:ℤ)+3113*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275337086562660+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2006837910)*(D.n0:ℤ)+(-1003239343)*(D.n1:ℤ)+1000221069*(D.n3:ℤ)+(-871384)*(ucu.nativeExceptional D:ℤ)+153054130*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x207:(0≤-506850577+1598*((D.W_F:ℤ)-5242874)+6392*(D.n0:ℤ)+3196*(D.n1:ℤ)+(-3196)*(D.n3:ℤ)+69*(ucu.nativeExceptional D:ℤ)∨0≤-449216612+1*((D.W_F:ℤ)-5242874)+2214*(D.n0:ℤ)+2214*(D.n1:ℤ)+1810*(D.n3:ℤ)+2076*(ucu.nativeExceptional D:ℤ)+3195*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275586550863590+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2016877492)*(D.n0:ℤ)+(-1008267567)*(D.n1:ℤ)+1005090725*(D.n3:ℤ)+(-931143)*(ucu.nativeExceptional D:ℤ)+151829947*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x218:(0≤-128449386+412*((D.W_F:ℤ)-5242874)+1648*(D.n0:ℤ)+824*(D.n1:ℤ)+(-824)*(D.n3:ℤ)+81*(ucu.nativeExceptional D:ℤ)∨0≤-1015091440+1*((D.W_F:ℤ)-5242874)+2638*(D.n0:ℤ)+2638*(D.n1:ℤ)+694*(D.n3:ℤ)+1990*(ucu.nativeExceptional D:ℤ)+3295*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤285028844686784+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2233601109)*(D.n0:ℤ)+(-1116687469)*(D.n1:ℤ)+1079564167*(D.n3:ℤ)+(-12232940)*(ucu.nativeExceptional D:ℤ)+105718419*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x249:(0≤-92622+1*(ucu.nativeExceptional D:ℤ)∨0≤-1306337138+1*((D.W_F:ℤ)-5242874)+2592*(D.n0:ℤ)+2592*(D.n1:ℤ)+(-200)*(D.n3:ℤ)+1650*(ucu.nativeExceptional D:ℤ)+3385*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤291916263622006+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2399704450)*(D.n0:ℤ)+(-1199765389)*(D.n1:ℤ)+1151716762*(D.n3:ℤ)+(-15768989)*(ucu.nativeExceptional D:ℤ)+89533873*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x331:(0≤-518811167+1653*((D.W_F:ℤ)-5242874)+6612*(D.n0:ℤ)+3306*(D.n1:ℤ)+(-3306)*(D.n3:ℤ)+272*(ucu.nativeExceptional D:ℤ)∨0≤-914284304+1*((D.W_F:ℤ)-5242874)+2580*(D.n0:ℤ)+2580*(D.n1:ℤ)+742*(D.n3:ℤ)+2036*(ucu.nativeExceptional D:ℤ)+3305*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤284461870669105+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2227618867)*(D.n0:ℤ)+(-1113694603)*(D.n1:ℤ)+1080015223*(D.n3:ℤ)+(-10953310)*(ucu.nativeExceptional D:ℤ)+107823314*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pcH182:(0≤-1242171021+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.nativeExceptional D:ℤ)+2510*((uby.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)∨0≤289357188014732+(-1000000000)*((D.W_F:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(ucu.nativeExceptional D:ℤ)+91522917*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (pcH205:(0≤-1301961095+((D.W_F:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(ucu.nativeExceptional D:ℤ)+2622*((uby.denominator (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)∨0≤289585667134805+(-1000000000)*((D.W_F:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(ucu.nativeExceptional D:ℤ)+90825385*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (eighthPrice:1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(ucu.nativeExceptional D:ℤ)-171022*((uby.denominator (D.gj 2)).natDegree:ℤ)<272773926485)
  (eighthEF:1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.nativeExceptional D:ℤ)-163876*((uby.denominator (D.gj 2)).natDegree:ℤ)<274204815936)
  (nqFourPrice:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)+95*(ucu.nativeExceptional D:ℤ)<286901244288)
  (nqNonflatPrice:(0≤283858208121-1000000*((D.W_F:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((uby.denominator (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(ucu.nativeExceptional D:ℤ)∨0≤-1304178515+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)∨0≤-1304178516+2795*((uby.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)))
  (haRootPrice:1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(ucu.nativeExceptional D:ℤ)-145541*((uby.denominator (D.gj 2)).natDegree:ℤ)<276881003626)
  (pcH212:0≤290057471476+(-1000000)*((D.W_F:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ)):
  ujH D∨(A.secondPhi B=0∧((Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ ¬T60.uoJ A B r) ∨ (BareCore69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ T60.uoJ A B r))):=by
 by_cases h:A.secondPhi B=0
 ·by_cases e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (uATH A B r e8gate)
  by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·by_cases hp:T60.uoJ A B r
   ·exact Or.inr ⟨h,.inr ⟨uBUt input h short39 tight42 obj,hp⟩⟩
   exact Or.inr ⟨h,.inl ⟨uBhv input h hp short39 tight42 extra65 e8gate obj,hp⟩⟩
  left
  unfold terminalPrices directObjective leadingObjective uhL at obj
  simp only[terminalCoordinates] at obj
  unfold ujH
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)<287670000000:=by
   have ht:=extra65.crossFour68
   simp only[terminalCoordinates] at ht
   apply (Int.cast_lt (R:=ℚ)).mp
   push_cast at ht ⊢
   exact ht
  by_cases paid73:ujH D
  ·exact paid73
  have hComp:=uCZy s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 a4 eft qat (uCR4 paid73) rear77 uADBB upper249 tight249 paired145002 cap249 pl77x0 pl77x7 pl77x8 pl77x9 pl77x10 pl77x11 pl77x12 pl77x13 pl77x19 pl77x25 pl77x52 pl77x59 pl77x60 pl77x61 pl77x68 pl77x74 pl77x75 pl77x80 pl77x99 pl77x170 pl77x195 pl77x197 pl77x198 pl77x199 pl77x200 pl77x207 pl77x218 pl77x249 pl77x331 pcH182 pcH205 eighthPrice eighthEF nqFourPrice nqNonflatPrice haRootPrice pcH212 input.cap input.primitive
  unfold ujH
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ

section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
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
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem uCav
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<533486)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ))
  (nonzero45:¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  ubf.uADF (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H; positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg]; exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=uABM j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0≤Y41:=by clear * - minY Y41;unfold Y41;omega
 let drop79:=min (4*2^j) ((alphaY (C A.eta) B.num B.den).natDegree-4*B.den.natDegree)
 have l79:2*2^j≤drop79:=by unfold drop79;clear * - minY43;omega
 have h79:drop79≤4*2^j:=min_le_left _ _
 have bound79:drop79+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  unfold drop79;clear * - minY43;omega
 have alt79:Y41≤(drop79:ℤ) ∨ 4*min H 2048≤(drop79:ℤ):=by
  unfold Y41 H drop79;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) ≤
   8*(B.den.natDegree:ℤ)+Y41-(drop79:ℤ):=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)≤_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFcut79 A B j J e gPow dPow i drop79 h79 bound79)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain ⟨ded72,dn72,yn72,cost72,top72,save79,top73⟩:=ubf.uCrW _
    ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (drop79:ℤ)
    (by positivity) (by clear * - bound79;omega)
    (fun i=>by simpa only[add_sub_assoc, Y41] using capsL i)
 have extra72:2*H≤ded72:=by unfold H;clear * - l79 save79;omega
 have more79:Y41≤ded72 ∨ 4*min H 2048≤ded72:=by clear * - alt79 save79;omega
 have hdeg39:eL.natDegree≤JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,jetDiv72,sel,W,Wn,psiEx73,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.uCZU JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39
 obtain ⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.uCZu JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-ded72) hHpos denL yn72 cost72 hdeg39).resolve_left nonzero45
 have jetCap:H*spatialDegree jet≤FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41 dn72
  unfold Y41
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2≤3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41 dn72
  unfold Y41
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp ∪ (terminalSupport (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ terminalSupport dc) ∪ terminalSupport ds) ∪ (terminalSupport Wg ∪ terminalSupport R2)) ∪ ((terminalSupport W ∪ terminalSupport zV) ∪ (terminalSupport gV ∪ terminalSupport rV))) ∪ (((terminalSupport kV ∪ terminalSupport dV) ∪ (terminalSupport yV ∪ terminalSupport log)) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ (uil D ∪ (terminalSupport jet ∪ ui8 D)))))
 have hsub_ds:terminalSupport ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:terminalSupport Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:terminalSupport R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   ((∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H → ubf.ub6 .g p' d' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) ∧
   (((∀(p':ℤ) (d':ubf.Line53) (C':ℤ),ubf.ubJ p' H → ubf.udV sel p' d' C' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)) ∧
   (∀(p':ℤ) (d':ubf.Line53) (C' u74:ℤ),ubf.ubJ p' H → ubf.uiA sel p' d' C' u74 →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+u74*ucl.upo A B x)) ∧
   ((∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H → ubf.uAQt mode sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet)) ∧
   (mode≠.z → sel=.skip → ∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H → ubf.u9u sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x R2))) ∧
   (∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H → ubf.ule mode sel p' d' C' E' →
    0≤d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet)))) ∧
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0≤ Q' → ubf.ufo t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → ubf.Valid49 t' ubf.ubL P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D cut pole x:ℤ)) ∧
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0≤ Q' → ubf.ufo t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
    P'.V=0 → 0≤ P'.A∧0≤ P'.B∧P'.C+4*Q'≤ P'.B → ubf.Valid51 t' ubf.ubL P' Q' →
   0≤P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((uhB D cut pole x:ℤ)+4*ord x ds+8*ord x dp)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=uAUJ x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact uAFp x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact uAUI x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact uAFq x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator → 0≤ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.un2 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)≤ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact (atW x).1
  have strongPole:sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator → min 0 (ord x root)≤ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht; omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
     FifthJet.Trial.un2 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
     (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨hb0,hνpos,hHν⟩ :=
    uAX3 data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|) ∧
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) ∧
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=uAjF (D:=D) x
  have one0:0≤uem D x:=by unfold uem; split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp → (data.pointNumbers x m).secondDenominator=0 :=
   fun h => (tnsp h).elim
  constructor
  ·constructor
   ·intro p' d' lev eligible
    have valid:=eligible.2.2.2
    have ne:(.g:ubf.Mode53)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=H_properties j level
    have value:= (moved x m kind atSite pr).utj (m:=.g) (S:=ord x Wg) pr
     one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
     (ubf.u33 gloc lowg) (fun _ => hh_pole) (fun _ => ucl.uy8 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
   ·constructor
    ·constructor
     ·intro p' d' C' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=H_properties j level
      have value:= (moved x m kind atSite pr).uCTW (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 (by
        by_cases hj:j≤11
        ·left
         exact_mod_cast (show 2^j≤2048 from Nat.pow_le_pow_right (by decide:0<2) hj)
        ·right
         exact_mod_cast (show 4096≤2^j from Nat.pow_le_pow_right (by decide:0<2) (by omega:12≤j))) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (ubf.u33 gloc lowg) hh_pole (ubf.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aux1 strongPole⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
     ·intro p' d' C' u74 lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=H_properties j level
      have value:= (moved x m kind atSite pr).uCTX (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (ubf.u33 gloc lowg) hh_pole (ubf.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aux1 strongPole⟩)
       (by rw[ucj];omega) (by rw[ucj];omega)
       (by rw[ucj];omega) lev valid
      unfold ubf.Line53.atSite at value
      unfold ucl.upo
      rw[hδ_eq,hv_eq]
      exact value
    ·constructor
     ·constructor
      ·intro p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=H_properties j level
       have value:= (moved x m kind atSite pr).uA32 (mode:=mode) (profile73:=ubf.urn mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (ubf.u33 gloc lowg) hh_pole (ubf.u0R wloc.forget strongPole)
        (fun _=>rfl) (by cases mode <;> rfl)
        (ubf.uA0N (ubf.uAUV jloc poleJ))
        (by
         intro hd h0 h1
         have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
          change ord x (ext (planeMap B.den))=_
          rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
         have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
         have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
         have dv:=jetDiv72 x hd
         rw[hj,hz,sub_zero,add_zero] at dv
         exact dv)
        (ubf.jLog72 hH jloc)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,_⟩:=hnearAll h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aux1 strongPole,ubf.uAUV fine poleJ⟩)
        lev valid
       unfold ubf.Line53.atSite at value
       exact value
      ·intro em73 sk73 p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=H_properties j level
       have value:= (moved x m kind atSite pr).uA32 (mode:=.e) (profile73:=ubf.urj) (J:=ord x R2) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
        (ubf.u33 gloc lowg) hh_pole (ubf.u0R wloc.forget strongPole)
        (fun h=>by cases h) rfl
        (ubf.uDyj (tloc em73 sk73))
        (fun h=>by cases h) (fun h=>by cases h)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,sk⟩:=hnearAll h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aux1 strongPole,
           ubf.uBPZ (sk em73 sk73)⟩)
        lev valid
       unfold ubf.Line53.atSite at value
       exact value
     ·intro p' d' C' E' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=H_properties j level
      have value:= (moved x m kind atSite pr).uCTV (mode:=mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       one0 one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
       (ubf.u33 gloc lowg) hh_pole (ubf.u0R wloc.forget strongPole)
       (ubf.uA0N (ubf.uAUV jloc poleJ))
       (by
        intro hd h0 h1
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        have dv:=jetDiv72 x hd
        rw[hj,hz,sub_zero,add_zero] at dv
        exact dv)
       (by
        intro hsel h0 h1 h2
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at hJmult;exact (mul_eq_zero.mp hJmult.symm).resolve_left hHpos.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
        exact (psiEx73 hsel x).1 hj hz h2)
       (by
        intro hsel md h0 h3
        have hj:(JL.rootMultiplicity x:ℤ)=1:=by
         apply mul_left_cancel₀ hHpos.ne'
         rw[mul_one,←hJmult,h0]
        exact (psiEx73 hsel x).2 md hj h3)
       (ubf.jLog72 hH jloc)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aux1,fresh,_⟩:=hnearAll h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aux1 strongPole,ubf.uAUV fine poleJ⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact uAEx x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).old.u99 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => up1 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
    hh_lo hh_unit hh_4 hh_mod1 (ubf.u33 gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512 → (data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact uAEx x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus rg one0 one (fun eq => up1 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (ubf.u33 gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=urE D sites hsub_one
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 have hR_cap:=uAGf A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=utG rn hdr
 have hlog_le0:H*spatialDegree log ≤ -H:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   ucW root sites hsub_root,ucW zV sites hsub_z,hdZ,
   ucW kV sites hsub_k,ucW dV sites hsub_d,
   ucW gV sites hsub_g,ucW yV sites hsub_y,
   ucW rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have heq:H*(spatialDegree root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R:=by
  unfold U
  unfold kV dV yV gV rV at hroot_sum
  linarith only[hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
 rw[heq] at capG
 rw[mul_assoc] at capG
 rw[heq,mul_assoc] at capW
 have capG72:=capG
 have capW72:=capW
 obtain ⟨capG,capW⟩:=ubf.uD1G (sel:=sel) dn72 capG72 capW72
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.caps52 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 have additional:=ubf.uBU6 t (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (T₀.natDegree:ℤ) H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
     ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
     ucW jet sites hsub_jet,ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun t' P' Q' qp rg sp vz plus val => by
    have sum43:=Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
     ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
     ucW jet sites hsub_jet,ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,
     hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    have grow:=add_le_add_left (add_le_add_left rec49 (4*(T₀.natDegree:ℤ))) (8*(pole.natDegree:ℤ))
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow qp) _))
 dsimp only
 obtain ⟨mn,dz,dy,dc'⟩:=uAXL A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)≤
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact uAkK T₀ tn sites)
 have claim:=ubf.uBTN bsum (sp:=ucl.uqW A B) (T73:=H*spatialDegree R2) (mode:=mode) (J:=H*spatialDegree jet) (sel:=sel) (W:=H*spatialDegree W) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree Wg) caps extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[ubf.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.1 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr capW
   unfold Y41 at cast
   cases sel <;> simp only[FifthJet.Trial.umu,ubf.uAYy] at cast ⊢ <;>
    push_cast at cast ⊢ <;> exact cast) (by
   have cases72:=ucG.umB.uA9U A B j J e Jn en gPow dPow num43 sites ded72 top72
   have bill72:=ubf.uDGY (sel:=sel) (z:=(B.den.natDegree:ℤ))
     (y:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) (d:=ded72) capG72 capW72 ((mul_le_mul_of_nonneg_left (min_le_left H 2048) (by decide : (0:ℤ)≤2)).trans extra72) cases72 more79
     (ucG.umB.give128x79 A B j J e Jn en gPow dPow num43 sites ded72 (fun k ok=>top72 k (.inl ok)))
   push_cast at bill72 ⊢
   exact bill72) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr jetCap0
   have dn:=(Int.cast_le (R:=ℚ)).mpr dn72
   unfold Y41 at cast
   cases mode <;>simp only[ubf.JFee72,FifthJet.Price] at cast ⊢ <;>push_cast at cast dn ⊢ <;>linarith only[cast,dn]) (by
   have low73:4*(B.den.natDegree:ℤ)+ded72≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
    clear * - yn72
    omega
   have val64:=ucG.umB.uA9U A B j J e Jn en gPow dPow num43 sites ded72 top72
   have val73:=ucG.umB.uCZZ A B j J e Jn en gPow dPow num43 sites ded72 extra72 low73 cost72 (fun k ok=>top73 k (by omega))
   have val32:=ucG.cashBand79 A B j J e Jn en gPow dPow num43 sites ded72 top73
   have h73:=ubf.uCQ4 (mode:=mode) extra72 low73 capG72 jetCap0 (sel:=sel) capW72 val64 val73 val32
   refine ⟨?_,?_⟩
   ·push_cast at h73 ⊢
    exact h73
   have more:=ucG.gridRat326 A B j J e Jn en df gPow dPow num43 sites
   dsimp only at more
   unfold ubf.Grid326
   push_cast at more ⊢
   exact more) (by
   have htrial:=cap20
   unfold Y41 at htrial
   rw [← mul_assoc]
   clear * - htrial dn72
   omega) (by
   intro em73 sk73 p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.1.2 em73 sk73 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW W sites hsub_W,ucW R2 sites hsub_2,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.1.1 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW W sites hsub_W,ucW jet sites hsub_jet,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2.2 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW W sites hsub_W,ucW jet sites hsub_jet,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.1.1 p' d' C' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' C' u74 lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.1.2 p' d' C' u74 lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW W sites hsub_W,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.uACI A B sites hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 rcases additional with ⟨h16,early⟩|⟨lo,guard⟩
 ·left
  rw[show min H 2048=16 by omega] at claim
  unfold U at early claim
  push_cast at early claim ⊢
  exact ⟨early,claim⟩
 have levels:=(ubf.uASd j H rfl lo).1
 right
 unfold U at claim guard
 push_cast at claim guard ⊢
 refine ⟨.g,min H 2048,by decide,levels,(fun h=>by cases h),(fun _=>⟨guard,claim⟩),?_,fun h => (h rfl).elim⟩
 obtain ⟨_,j',c',x',S',_,band,fee,total,_⟩:=claim
 exact ⟨j',c',x',S',band,fee,total⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.ube
def u9g (uAHq:Prop) (db dt back δ boost:ℚ) (_count:ℕ) (a degR zDen degK degU degY nLow nOne nThree sp:ℚ):Prop :=
  (ubf.uADF db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp ∨ uAHq) ∨
  ubf.uiR .f 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp ∨
  (DirectCaps70 degR zDen degK degU degY nLow nOne nThree a ∨
   ubf.AuxNear76 db dt back δ degR zDen degK degU degY nLow nOne nThree) ∨
  ubf.uiR .p 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp
def uAQz (uAHq:Prop) (db dt back δ boost:ℚ) (count:ℕ) (a:ℚ) (x:ℕ → ℚ):Prop :=
 u9g uAHq db dt back δ boost count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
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
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uCar
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<533486)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree (ucl.uqW A B):=by
 have all (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (hrange:t=.h512 → ((2^j:ℕ):ℤ)=512∨1024≤((2^j:ℕ):ℤ)) :
   let degR:ℚ:=spatialDegree R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=spatialDegree (udG p q r)
   let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree (ucl.uqW A B):=by
  unfold u9g
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.uADh (J.map jK) (e.map jK) root
   ·rcases uCau
     data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48)
    ·exact Or.inl (Or.inl hg48)
   by_cases p73:((2^j:ℕ):ℤ)=128
   ·left;right
    intro cut73 pole73 T73 tn73 cn73 pn73 moved73
    have offer:=(uA9v data cut73 pole73 T73 tn73 cn73 pn73 (moved73 data) p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn t range tnsp hrange g45 s45).1 p73
    try dsimp only at offer
    push_cast at offer
    rw[ucl.uqq (A:=A) (B:=B) (r:=r),ucl.umx (A:=A) (B:=B) (r:=r),ucl.u5t (A:=A) (B:=B) (r:=r)] at offer
    exact offer
   rcases (uA9v data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
    t range tnsp hrange g45 s45).2 p73 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl (Or.inl hg48)
  exact Or.inl (Or.inl (uCav data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
   t range tnsp hrange g45))
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases mid:j≤8
 ·have range:ubf.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7∨j=8:=by omega
   rcases h with rfl|rfl<;>simp[ubf.Window.bound]
  exact all _ range (fun h => by cases h) (fun h => by cases h)
 have h9:9≤j:=by omega
 have h512:(512:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:ubf.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold ubf.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h => by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left; subst j; norm_num
 right
 have h1024:(1024:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10≤ j)
 exact_mod_cast h1024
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uCao
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<533486)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4))) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (u9w degR zDen degK degU degY nLow nThree ∧
   u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree (ucl.uqW A B)) ∨
  (rationalDerivative root≠0 ∧ hasseR (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) ∨
  (u9x degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ) ∧
   u9y degR zDen degK degU degY nLow nThree ∧
   uADg degR zDen degK degU degY nLow nThree∧rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   uA9s data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   uA9u data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   uAiz data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl ⟨uA9t data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    uCar data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ufC
private theorem uCXw (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (ufj x∧url x∧lossE x∧uAQz (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)∨T60.uoJ A B r∨(upy x∧uo1 x∧url x∧(u9W x ((uby.denominator (D.gj 2)).natDegree:ℚ)∨u9V x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ))):=by
 have native:=input
 obtain ⟨C₄,cp,rp⟩:=uBEy data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=uCao data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change (uARZ x∧uAQz (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)∨(rationalDerivative f≠0 ∧ hasseR (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)∨(uAZR x∧uAZS x∧uAox x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (ufj x∧url x∧lossE x∧uAQz (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.uABL D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)∨T60.uoJ A B r∨(upy x∧uo1 x∧url x∧(u9W x ((uby.denominator (D.gj 2)).natDegree:ℚ)∨u9V x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold uARZ u9w at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_,ar⟩
  ·unfold uARY at hI
   unfold ufj uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold url qDegree uDegree yDegree
   linarith only[cor]
  ·exact uCap data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  exact T60.uAuG data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·right
  right
  unfold uAZR u9x at hIII
  unfold uAZS u9y at h72
  unfold upy uo1 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by change 0≤(D.n1:ℚ);positivity
  have n3:0≤x 6:=by change 0≤(D.n3:ℚ);positivity
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   uDiY data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ cut pole T₀ cn pn tn moved
    j j4 J e Jn en df gPow dPow f hf hdr⟩
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem uBPA [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,um0 data cut pole T₀) (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤319566000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤323375000+1145*(D.n3:ℤ))
  (extra65:StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)) :
  terminalPrices (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    url x∧(ubf.shift76 x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ) (ukG T₀) ∨ T60.u9Z A B r)):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=uAHe (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1300*(2*x 4+x 5)≤319566000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤323375000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz hshort htight extra65 e8gate
 have even:=uCBA rows hz hshort htight extra65 e8gate (by simp only[terminalCoordinates];positivity)
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.uBFf B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (bill.resolve_right nb))
 ·rcases uCXw data cut pole T₀ tn cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold uAQz u9g at ar
   rcases ar with (g|fast)|p|(e|near76)|f
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at ag
    exact Or.inr ⟨cor,.inl (.inl (.inl (.inl ⟨ri,le,ag⟩)))⟩
   ·exact Or.inr ⟨cor,.inr ⟨ri,le,fast⟩⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at p
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inl p⟩))⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at e
    exact Or.inl (uB73 rows hz hshort htight extra65 ri cor le e)
   ·exact Or.inr ⟨cor,.inl (.inr near76)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(terminalCoordinates A B r) 8 by simp[terminalCoordinates]] at f
    exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,.inr f⟩))⟩
  ·exact (nb h).elim
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,.inl (.inl (.inl (.inr ⟨ri,le,h⟩)))⟩
end ProximityPrize.SubmissionBinaryLower.ucl
