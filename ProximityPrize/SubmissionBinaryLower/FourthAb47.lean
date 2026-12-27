import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def CrossObjective6430 (D:KerD45Data):Prop:=
 (295515923869≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) ∨
 297835248260≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) ∨
 277311366975≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 281065840378≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282040325851≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282206014689≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284116574502≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294233993343≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282259722475≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (294412191820≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 292299319637≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276885728852≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ) ∨
 298085990513≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 290662395493≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287150154791≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287864040764≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 292510424962≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 286519128303≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(B6407H16Total.nativeExceptional D:ℤ) ∨
 291539703843≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(B6407H16Total.nativeExceptional D:ℤ) ∨
 286205864369≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 (290227268289≤1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) ∨
 290550848011≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) ∨
 289189282984≤1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((narrowSites65 D).card:ℤ) ∨
 293934071499≤1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((narrowSites65 D).card:ℤ) ∨
 (((narrowSites65 D).card:ℤ)+(D.n1:ℤ)≤32000 ∧ 0≤-78993322-((D.W_F:ℤ)-5242874)+7296*((narrowSites65 D).card:ℤ)-748*(D.n0:ℤ)-748*(D.n1:ℤ)+5488*(D.n3:ℤ) ∧ 315024201308≤1000000*((D.W_F:ℤ)-5242874)+2561511*(D.n0:ℤ)+1280670*(D.n1:ℤ)-1201544*(D.n3:ℤ)+258650*((narrowSites65 D).card:ℤ)+182000*((narrowOne71 D).card:ℤ)) ∨
 (((narrowSites65 D).card:ℤ)+(D.n1:ℤ)≤32000 ∧ 0≤860547082-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((narrowSites65 D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ) ∧ 287956294983≤1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156193*((narrowSites65 D).card:ℤ)) ∨
 (0≤1057078674-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)+8244*(D.n3:ℤ) ∧
   291111936007≤1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ))))
end
section
def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<329792001+1053*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1302*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315373000+1197*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤318477000+1145*(D.n3:ℤ) ∧
  (¬ CrossObjective6430 D)∧A.secondPhi B=0 ∧
  StableGuard72 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
  (FitsBare69 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ ((Fits72 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ) ∧ ¬T60.Bypass69 A B r) ∨ T60.Bypass69 A B r))
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤338379)∧D.n0+D.n1≤19000 ∧
  D.n3≤19800∧198100≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤104100+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+18000 ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤343800:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[terminalCoordinates] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1268*(2*(D.n0:ℤ)+D.n1)≤314895000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤19000:=by exact_mod_cast lo
 have vh:D.n3≤19800:=by norm_cast at hi <;> omega
 have hd:198100≤(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine ⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤338379)∧D.n0+D.n1≤19000 ∧
  D.n3≤19800∧198100≤(denominator (D.gj 2)).natDegree:=by
 have:=h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤338379)∧D.n0+D.n1≤19000 ∧
  D.n3≤19800∧198100≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open Fourth47
def abTail48 (D:KerD45Data):Prop:=
 1000*cost D+1280*(2*D.n0+D.n1)≤314511000+1210*D.n3 ∧
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<292183789608 ∧
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((tags47 D).card:ℤ)-D.n3)<297850305508 ∧
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((tags47 D).card:ℤ)-D.n3)<294963678233
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1302*(2*D.n0+D.n1)≤315373000+1197*D.n3∧D.gj 1≠0∧abTail48 D
theorem AbInput47.mu63 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<287864040764:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
 omega
theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem AbInput47.high49 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem ab_num47 (t n m v d:ℤ)
  (nn:0≤ n) (mn:0≤ m) (vn:0≤ v)
  (h:2097166+11*v≤7*t+8*(n+m))
  (even:t-d+2097166+11*v≤7*t+8*(n+m)) (deg:d≤t)
  (sh:1000*t+1280*(2*n+m)≤314511000+1210*v)
  (short:1000*t+1280*(n+m)≤314511000+1210*v)
  (width:1000*t+1268*(n+m)≤314895000+1186*v)
  (price:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<292183789608)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<292510424962)
  (bonus: ¬ 292299319637≤1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2476003*n+1237926*m-1146104*v-72630*d<294233993343)
  (no: ¬ 290550848011≤1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m≤361975∧n+m+v≤92088∧v≤39696∧194352≤ d ∧
   t+n+m≤322279+v∧100*t+200*(n+m)≤37871100∧4*t+5*(n+m)≤1087094+d∧16*(t+n+m)+(n+m)≤3336815+7*d:=by
 push Not at no bonus
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only [nn,mn,h,width]
 ·linarith only [nn,vn,h,deg,extra]
 ·linarith only [nn,mn,h,width]
 ·linarith only [nn,vn,h,even,deg,extra]
 ·linarith only [nn,mn,h,width]
 ·linarith only [nn,h,deg,low,extra]
 ·linarith only [nn,mn,h,even,deg,short,width]
 ·linarith only [nn,mn,vn,h,even,deg,bonus,short,width,price,low,extra,no]
theorem AbInput47.low65 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  (denominator (D.gj 2)).natDegree≤cost D ∧
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<292510424962:=by
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have lo:=D.hWF_lo
 obtain ⟨_,_,bad,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<292510424962:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem AbInput47.all60 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤361975)∧D.n0+D.n1+D.n3≤92088 ∧
  D.n3≤39696∧194352≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤322279+D.n3 ∧
   100*cost D+200*(D.n0+D.n1)≤37871100 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1087094+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3336815+7*(denominator (D.gj 2)).natDegree:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_,tail⟩:=h
 have short:=f.cap.short
 have width:=f.width63
 rw[loc_deg,low_card] at width short
 obtain ⟨shB,tail,_⟩:=tail
 have even:=f.even67
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have nrow: ¬ 290550848011≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 10 right
  right;left
  exact paid
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<292510424962:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)<294233993343:=by
  by_contra paid
  apply bad
  unfold CrossObjective6430
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  omega
 have bonus: ¬ 292299319637≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width short ⊢
 unfold wY at high sh shB lo even adeg width short ⊢
 have b:=ab_num47 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤361975)∧D.n0+D.n1≤92088 ∧
  D.n3≤39696∧194352≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤361975)∧D.n0+D.n1≤92088 ∧
  D.n3≤39696∧194352≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem AbInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
   100*cost D+200*(D.n0+D.n1)≤37871100 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1087094+(denominator (D.gj 2)).natDegree∧
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3336815+7*(denominator (D.gj 2)).natDegree:=
 h.all60.2.2.2.2.2
