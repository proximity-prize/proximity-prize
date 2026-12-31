import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
def HighRidge (t n₀ n₁ v:ℤ):Prop :=
 ((207500:ℤ)≤t ∧ 62626≤2*n₀+n₁-v) ∨
 ((226200:ℤ)≤t ∧ 51764≤2*n₀+n₁-v) ∨
 ((240350:ℤ)≤t ∧ 43545≤2*n₀+n₁-v) ∨
 ((251400:ℤ)≤t ∧ 37127≤2*n₀+n₁-v) ∨
 ((260250:ℤ)≤t ∧ 31986≤2*n₀+n₁-v)
def uARE75 (t n₀ n₁ v e z:ℤ): Prop :=
 HighRidge t n₀ n₁ v ∧
 0≤1111331816-1*t-2616*n₀-2616*n₁-394*v-2616*e-3386*z ∧
 0 < -12447338321846329919332+42739698067056100*t+101565868415174038*n₀+50778561907684082*n₁-48334597151232780*v+73138656432*e-3732617117364672*z ∧
 0 < -12448065168844764109092+42739695966637732*t+101566343648287062*n₀+50779039636696050*n₁-48332486485022796*v+553363134000*e-3732824068167744*z ∧
 0 < -12448703134798019139588+42739489015834660*t+101566823527159638*n₀+50779519515568626*n₁-48332414209688012*v+1033242006576*e-3732409983121664*z ∧
 0 < -24894676624578043391414+85479396068474126*t+203131736674367934*n₀+101557123737384864*n₁-96669194228235428*v+146277312864*e-7465234228996846*z ∧
 0 < -24896130318574911770934+85479391867637390*t+203132687140593982*n₀+101558079195408800*n₁-96664972895815460*v+1106726268000*e-7465648130602990*z ∧
 0 < -24897406250481421831926+85478977966031246*t+203133646898339134*n₀+101559038953153952*n₁-96664828345145892*v+2066484013152*e-7464819960510830*z
end ProximityPrize.SubmissionBinaryLower.ut2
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
def ujH (D:ubN):Prop:=
 (299640*1000000≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) ∨
 302237*1000000≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) ∨
 280018*1000000≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ) ∨
 284235*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ) ∨
 285253*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ) ∨
 285458*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ) ∨
 287526*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ) ∨
 297055*1000000≤1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ) ∨
 285527*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ) ∨
 (298584*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ) ∨
 296314*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ) ∨
 279781*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ) ∨
 302298*1000000≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 294341*1000000≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 290723*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ) ∨
 291457*1000000≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 296526*1000000≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 289862*1000000≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ) ∨
 295392*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ) ∨
 289773*1000000≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ)) ∨
 (293964*1000000≤1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) ∨
 294170*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) ∨
 (292968*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) ∨
 (0≤4203265-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*((uiU.spots D).card:ℤ) ∧ 3193192768887≤10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886704*(D.n3:ℤ)+3123213*((uiU.spots D).card:ℤ))) ∨
 297944*1000000≤1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) ∨
 ((((urW D).card:ℤ)+(D.n1:ℤ)≤60000 ∧ 3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((D.W_F:ℤ)-5242874)≤290000000 ∧ 0≤691118-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((uiU.spots D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ) ∧ 318835003010≤1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+63952*((uiU.spots D).card:ℤ)) ∨
 (((urW D).card:ℤ)+(D.n1:ℤ)≤60000 ∧ 3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((D.W_F:ℤ)-5242874)≤290000000 ∧ 0≤691118-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((uiU.spots D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ) ∧ (319164502724≤1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+175269*((uiU.spots D).card:ℤ) ∨ (319265228959≤1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+204541*((uiU.spots D).card:ℤ) ∧ 161767831552680≤570000000*((D.W_F:ℤ)-5242874)+1466056530*(D.n0:ℤ)+732929370*(D.n1:ℤ)-689619060*(D.n3:ℤ)-492997332*((urW D).card:ℤ)-534928242*((u2S D).card:ℤ)+190374300*((uo7 D).card:ℤ))))) ∨
 ((((urW D).card:ℤ)+(D.n1:ℤ)≤80000 ∧ 0≤811530378-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ) ∧ 291502600098≤1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) ∨
 (((urW D).card:ℤ)+(D.n1:ℤ)≤80000 ∧ 2702*((urW D).card:ℤ)+600*((D.W_F:ℤ)-5242874)≤270000000 ∧ 0≤811530378-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ) ∧ 292294827141≤1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.spots D).card:ℤ))) ∨
 ((((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤292844→0≤1788184254-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)) ∧
   294888234316≤1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ)) ∨
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤292844 →
   ut2.uARE75 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (ucu.nativeExceptional D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd {D:ubN} (s:ubh D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (udN D)≠0 ∧
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<335856001+1053*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤319566000+1197*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤323375000+1145*(D.n3:ℤ) ∧
  (¬ ujH D)∧A.secondPhi B=0 ∧
  StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧
  (FitsBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ (((Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∨ T60.u9Z A B r) ∧ ¬T60.uoJ A B r) ∨ T60.uoJ A B r))
theorem uqd.uu3 {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤347067)∧D.n0+D.n1≤20272 ∧
  D.n3≤23813∧193329≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤115347+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500 ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤348200:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)≤318825000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤20272:=by exact_mod_cast lo
 have vh:D.n3≤23813:=by norm_cast at hi <;> omega
 have hd:193329≤(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;linarith only [gap]
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.area77x9 {D:ubN} {s:ubh D} (h:uqd s):D.n0+D.n1+D.n3≤24100:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,fit,_⟩:=h
 have a:=fit.area
 simp only[terminalCoordinates] at a
 exact_mod_cast a
theorem uqd.boundStrong {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤347067)∧D.n0+D.n1≤20272 ∧
  D.n3≤23813∧193329≤(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound {D:ubN} {s:ubh D} (h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤347067)∧D.n0+D.n1≤20272 ∧
  D.n3≤23813∧193329≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem uqd.nonzero {D:ubN} {s:ubh D} (h:uqd s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ub2
def uAZU (D:ubN):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)≤318431000+1210*D.n3 ∧
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<296332000000 ∧
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<302386503977 ∧
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<299250575978 ∧
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1155158*(D.n1:ℤ)-1107443*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<288003*1000000 ∧
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
     95867*((denominator (D.gj 2)).natDegree:ℤ)<288398*1000000 ∧
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((tags47 D).card:ℤ)-D.n3)<302435567580 ∧
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((tags47 D).card:ℤ)-D.n3)<445690818419 ∧
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((tags47 D).card:ℤ)-D.n3)<295665168235
def ui1 {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ ujH D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤319566000+1197*D.n3∧D.gj 1≠0∧uAZU D
theorem ui1.mu63 {D:ubN} {s:ubh D} (h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<291457000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
 omega
theorem ui1.nonzero {D:ubN} {s:ubh D} (h:ui1 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.high49 {D:ubN} {s:ubh D} (h:ui1 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uBS0 (t n m v d:ℤ)
  (nn:0≤ n) (mn:0≤ m) (vn:0≤ v)
  (h:2097166+11*v≤7*t+8*(n+m))
  (even:t-d+2097166+11*v≤7*t+8*(n+m)) (deg:d≤t)
  (sh:1000*t+1278*(2*n+m)≤318431000+1210*v)
  (width:1000*t+1266*(n+m)≤318825000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<296332000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<296526000000)
  (bonus: ¬ 296314*1000000≤1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<297055000000)
  (no: ¬ 294170*1000000≤1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m≤377998∧n+m+v≤115347∧v≤49893∧167771≤ d ∧
   t+n+m≤328105+v∧(100*t+200*(n+m)≤39915713∧250*t+493*(n+m)≤99146187)∧4*t+5*(n+m)≤1136119+d∧16*(t+n+m)+(n+m)≤3506397+7*d∧8*t+10*(n+m)≤2160088+2*d+4*v∧2*t+3*(n+m)≤681581+2*v∧t+n+m≤115347+d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.low65 {D:ubN} {s:ubh D} (h:ui1 s):
  (denominator (D.gj 2)).natDegree≤cost D ∧
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296526000000:=by
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296526000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem ui1.all60 {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤377998)∧D.n0+D.n1+D.n3≤115347 ∧
  D.n3≤49893∧167771≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤328105+D.n3 ∧
   (100*cost D+200*(D.n0+D.n1)≤39915713∧250*cost D+493*(D.n0+D.n1)≤99146187) ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1136119+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3506397+7*(denominator (D.gj 2)).natDegree∧
    8*cost D+10*(D.n0+D.n1)≤2160088+2*(denominator (D.gj 2)).natDegree+4*D.n3∧
    2*cost D+3*(D.n0+D.n1)≤681581+2*D.n3 ∧
    cost D+(D.n0+D.n1)≤115347+(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[loc_deg,low_card] at width
 obtain ⟨shB,tail,_⟩:=tail
 have even:=f.even67
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have nrow: ¬uwT D:=by
  intro paid
  apply bad
  unfold ujH
  iterate 10 right
  right;left
  unfold uwT at paid
  omega
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296526000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<297055000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  omega
 have bonus: ¬ 296314*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width ⊢
 unfold wY at high sh shB lo even adeg width ⊢
 have b:=uBS0 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem ui1.narrow {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤377998)∧D.n0+D.n1≤115347 ∧
  D.n3≤49893∧167771≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem ui1.bound {D:ubN} {s:ubh D} (h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤377998)∧D.n0+D.n1≤115347 ∧
  D.n3≤49893∧167771≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3 {D:ubN} {s:ubh D} (h:ui1 s):
   (100*cost D+200*(D.n0+D.n1)≤39915713∧250*cost D+493*(D.n0+D.n1)≤99146187) ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1136119+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3506397+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.all60;omega
