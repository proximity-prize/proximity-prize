import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low5:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369]
theorem unQ : low5.length ≤ 6+1 ∧ atIndex low5 6 ≠ 0 := by decide +kernel
def high5:List BF64:=[elt 14420655465752952238,elt 4710471732561905925,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881,elt 16764069514853605424,elt 15602645750351760181,elt 10193398186043413672,elt 11578650651619446560,elt 11082109901165224450,elt 644677884509234062,elt 4824954489184847634,1]
theorem uhw : high5.length ≤ 14+1 ∧ atIndex high5 14 ≠ 0 := by decide +kernel
private theorem uDJr:row21=plus low5 (shift 7 high5):=by decide +kernel
theorem split5:Ndom=linear emb low5+(linear emb high5)^(2^7):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJr,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
private theorem uDJs:row21=plus low6 (shift 8 high6):=by decide +kernel
theorem split6:Ndom=linear emb low6+(linear emb high6)^(2^8):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJs,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
def low10:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859,elt 92055202510182831]
def high10:List BF64:=[elt 2774053160146792314,elt 8031593149098091057,elt 1626954117443241611,elt 6945055332103790914,elt 9896383770254419902,elt 16930338137087454346,elt 9184863446473525817,elt 16213640378404798014,elt 18050574894283569328,1]
private theorem uDJn:row21=plus low10 (shift 12 high10):=by decide +kernel
theorem uBOD:Ndom=linear emb low10+(linear emb high10)^(2^12):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJn,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def uAfA:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 11574401892022233803,elt 2108078730378459559,elt 11438190535924210690,elt 15275790936761994251,elt 8469060716251034310,elt 12063681978009456417,elt 8515907019988231526,elt 5635760456252365029,elt 12412441098559120999]
private theorem uBYu:combine 2 (elt 1) (elt 92055202510182831) low10 high10=uAfA ++ List.replicate 1 0:=by decide +kernel
private def uAfB:List BF64:=[elt 15106501456131604877,elt 7124804034204327684,elt 3234641838310750879,elt 9433053213226626093,elt 4325410607961985624,elt 13832377014660227425,elt 9897450749005147222,elt 8817285262794231202,elt 11919089773744121040,elt 1111810239747428149]
private theorem uBYv:combine 1 (elt 1) (elt 12412441098559120999) uAfA high10=uAfB ++ List.replicate 1 0:=by decide +kernel
private def uAFO:List BF64:=[elt 11579477031882040919,elt 17360612124067773409,elt 3797436788002331968,elt 13487322730764239111,elt 7055588858752974632,elt 9070047192346661771,elt 17526184174358562435,elt 11840774068290235230,elt 12961414941658779264]
private theorem uBY5:combine 0 (elt 1) (elt 1111810239747428149) uAfB high10=uAFO ++ List.replicate 1 0:=by decide +kernel
private def uAfG:List BF64:=[elt 14902943033509586186,elt 13797141072923418356,elt 4944842786214453160,elt 2007571657942919189,elt 13558017685939116038,elt 11758972932360618947,elt 11284361489917888672,elt 3908569931081327986,elt 7766647661374004176]
private theorem uBY6:combine 1 (elt 17811767336050898589) (elt 1) high10 uAFO=uAfG ++ List.replicate 1 0:=by decide +kernel
private def uAFP:List BF64:=[elt 10653401315805079864,elt 17456263073716726999,elt 15838640618491087408,elt 692652909312153618,elt 1979597791382204002,elt 11037417051152128585,elt 10552502876277498381,elt 11409570852173069963]
private theorem uBY7:combine 0 (elt 12961414941658779264) (elt 7766647661374004176) uAfG uAFO=uAFP ++ List.replicate 1 0:=by decide +kernel
private def uAfH:List BF64:=[elt 9926005949493934419,elt 18090284580025002531,elt 466497180568729894,elt 14340569901356207211,elt 10755566916232857102,elt 4384081159749788811,elt 3462783209426229395,elt 16548571530320616105]
private theorem uBY8:combine 1 (elt 14778771677170118772) (elt 12961414941658779264) uAFO uAFP=uAfH ++ List.replicate 1 0:=by decide +kernel
private def uAFQ:List BF64:=[elt 11197720745953492859,elt 2235277437319214854,elt 6152668505707452235,elt 290874265094782238,elt 15271731085557254782,elt 16209667634290487131,elt 11000268974075111052]
private theorem uBY9:combine 0 (elt 11409570852173069963) (elt 16548571530320616105) uAfH uAFP=uAFQ ++ List.replicate 1 0:=by decide +kernel
private def uAfI:List BF64:=[elt 1218505136521308399,elt 10484223484821529908,elt 7038505555832668223,elt 18281194298149350427,elt 17082541683468548578,elt 14577270053302096649,elt 9789378885795694530]
private theorem uBZA:combine 1 (elt 11279194427220422097) (elt 11409570852173069963) uAFP uAFQ=uAfI ++ List.replicate 1 0:=by decide +kernel
private def uAFR:List BF64:=[elt 9648753053925498673,elt 6560081467284649759,elt 11638172211914379532,elt 18357219537349130137,elt 17125401210568660849,elt 17988623407375778777]
private theorem uBZB:combine 0 (elt 11000268974075111052) (elt 9789378885795694530) uAfI uAFQ=uAFR ++ List.replicate 1 0:=by decide +kernel
private def uAfJ:List BF64:=[elt 2863179423434439215,elt 9724984166955498838,elt 12479630699809232925,elt 2668732703780546686,elt 4275617587294419153,elt 3900528810415749755]
private theorem uBZC:combine 1 (elt 1574564357611256348) (elt 11000268974075111052) uAFQ uAFR=uAfJ ++ List.replicate 1 0:=by decide +kernel
private def uAFL:List BF64:=[elt 9108607607494433800,elt 474442185236120812,elt 12333471540327899469,elt 4739889345649281520,elt 2894309947108183271]
private theorem uBYw:combine 0 (elt 17988623407375778777) (elt 3900528810415749755) uAfJ uAFR=uAFL ++ List.replicate 1 0:=by decide +kernel
private def uAfC:List BF64:=[elt 14774922568411780327,elt 11908034960259720339,elt 5658127925660448160,elt 13030502387401586416,elt 3039074390627488984]
private theorem uBYx:combine 1 (elt 4505141897472348946) (elt 17988623407375778777) uAFR uAFL=uAfC ++ List.replicate 1 0:=by decide +kernel
private def uAFM:List BF64:=[elt 18149698032873847905,elt 17211414058697298123,elt 4144920916635827874,elt 2099366104733923130]
private theorem uBYy:combine 0 (elt 2894309947108183271) (elt 3039074390627488984) uAfC uAFL=uAFM ++ List.replicate 1 0:=by decide +kernel
private def uAfD:List BF64:=[elt 15676750667439580677,elt 12976673097829699270,elt 3677181656200922041,elt 4158727106741047420]
private theorem uBYz:combine 1 (elt 594308217286731935) (elt 2894309947108183271) uAFL uAFM=uAfD ++ List.replicate 1 0:=by decide +kernel
private def uAFN:List BF64:=[elt 7828194763663490404,elt 15800407742037503785,elt 1113633499674186179]
private theorem uBY0:combine 0 (elt 2099366104733923130) (elt 4158727106741047420) uAfD uAFM=uAFN ++ List.replicate 1 0:=by decide +kernel
private def uAfE:List BF64:=[elt 10731328771540574292,elt 1352771873953751502,elt 14052102283484052147]
private theorem uBY1:combine 1 (elt 5121374416809304501) (elt 2099366104733923130) uAFM uAFN=uAfE ++ List.replicate 1 0:=by decide +kernel
private def uATh:List BF64:=[elt 4850549991168089363,elt 3596471797603527668]
private theorem uBY2:combine 0 (elt 1113633499674186179) (elt 14052102283484052147) uAfE uAFN=uATh ++ List.replicate 1 0:=by decide +kernel
private def uAfF:List BF64:=[elt 3317653127565298790,elt 12037782153829849111]
private theorem uBY3:combine 1 (elt 3966628451040187303) (elt 1113633499674186179) uAFN uATh=uAfF ++ List.replicate 1 0:=by decide +kernel
private def uAwE:List BF64:=[elt 2627299341764893037]
private theorem uBY4:combine 0 (elt 3596471797603527668) (elt 12037782153829849111) uAfF uATh=uAwE ++ List.replicate 1 0:=by decide +kernel
theorem uCOS {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow10:leval ι low10 x=0) (xhigh10:leval ι high10 x=0):x=0:=by
 have xgcd10_0:=lcombine ι 2 1 (elt 1) (elt 92055202510182831) uAfA uBYu xlow10 xhigh10
 have xgcd10_1:=lcombine ι 1 1 (elt 1) (elt 12412441098559120999) uAfB uBYv xgcd10_0 xhigh10
 have xgcd10_2:=lcombine ι 0 1 (elt 1) (elt 1111810239747428149) uAFO uBY5 xgcd10_1 xhigh10
 have xgcd10_3:=lcombine ι 1 1 (elt 17811767336050898589) (elt 1) uAfG uBY6 xhigh10 xgcd10_2
 have xgcd10_4:=lcombine ι 0 1 (elt 12961414941658779264) (elt 7766647661374004176) uAFP uBY7 xgcd10_3 xgcd10_2
 have xgcd10_5:=lcombine ι 1 1 (elt 14778771677170118772) (elt 12961414941658779264) uAfH uBY8 xgcd10_2 xgcd10_4
 have xgcd10_6:=lcombine ι 0 1 (elt 11409570852173069963) (elt 16548571530320616105) uAFQ uBY9 xgcd10_5 xgcd10_4
 have xgcd10_7:=lcombine ι 1 1 (elt 11279194427220422097) (elt 11409570852173069963) uAfI uBZA xgcd10_4 xgcd10_6
 have xgcd10_8:=lcombine ι 0 1 (elt 11000268974075111052) (elt 9789378885795694530) uAFR uBZB xgcd10_7 xgcd10_6
 have xgcd10_9:=lcombine ι 1 1 (elt 1574564357611256348) (elt 11000268974075111052) uAfJ uBZC xgcd10_6 xgcd10_8
 have xgcd10_10:=lcombine ι 0 1 (elt 17988623407375778777) (elt 3900528810415749755) uAFL uBYw xgcd10_9 xgcd10_8
 have xgcd10_11:=lcombine ι 1 1 (elt 4505141897472348946) (elt 17988623407375778777) uAfC uBYx xgcd10_8 xgcd10_10
 have xgcd10_12:=lcombine ι 0 1 (elt 2894309947108183271) (elt 3039074390627488984) uAFM uBYy xgcd10_11 xgcd10_10
 have xgcd10_13:=lcombine ι 1 1 (elt 594308217286731935) (elt 2894309947108183271) uAfD uBYz xgcd10_10 xgcd10_12
 have xgcd10_14:=lcombine ι 0 1 (elt 2099366104733923130) (elt 4158727106741047420) uAFN uBY0 xgcd10_13 xgcd10_12
 have xgcd10_15:=lcombine ι 1 1 (elt 5121374416809304501) (elt 2099366104733923130) uAfE uBY1 xgcd10_12 xgcd10_14
 have xgcd10_16:=lcombine ι 0 1 (elt 1113633499674186179) (elt 14052102283484052147) uATh uBY2 xgcd10_15 xgcd10_14
 have xgcd10_17:=lcombine ι 1 1 (elt 3966628451040187303) (elt 1113633499674186179) uAfF uBY3 xgcd10_14 xgcd10_16
 have xgcd10_18:=lcombine ι 0 1 (elt 3596471797603527668) (elt 12037782153829849111) uAwE uBY4 xgcd10_17 xgcd10_16
 have nz:ι (elt 2627299341764893037)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 2627299341764893037)*x+0=0 at xgcd10_18
 exact (mul_eq_zero.mp (by simpa using xgcd10_18:ι (elt 2627299341764893037)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem uACm {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (i:I) :
  let A:=((D.gj 2).map ι).rootMultiplicity (ufu i)
  let f:=(D.ResY.map ι).rootMultiplicity (ufu i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (ufu i)
  (A+11+u1M D i≤f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0)) ∧
  (D.k i=1 → f=A+4 → ∀ m,2*A+10+m=5*w+8 → uACn A m):=by
 dsimp only
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have hord:=uABS S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[← map_pow]; ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hcap:=cap i
 let exc (i:I):=D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have hcases:D.k i=0∨D.k i=1∨D.k i=2∨D.k i=3:=by omega
 rcases hcases with hk | hk | hk | hk
 ·simp[u1M,hk]
  have ha:=uApA _ _ _ hm_ge
  rw[hk] at hord
  omega
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  have ha:=uApB _ _ _ (by omega) hm_ge hmod h1
  refine ⟨by omega,?_⟩
  intro hf m hm
  exact uD15 _ _ _ _ _ hmod hm_ge h1 hform (by omega) (by omega) hf (by simpa using hm)
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  by_cases he:exc i
  ·rw[ite_eq_left he.2]
   have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
    rw[IsRoot,hnode,eval_map_apply,uAnh D mid i he.2,map_zero]
   have hAge:1≤((D.gj 2).map ι).rootMultiplicity (ufu i) :=
    (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
   have ha:=uApD _ _ _ hAge (by omega) hm_ge hmod
   omega
  ·rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z => he ⟨hk,z⟩)]
   have ha:=uApC _ _ _ (by omega) hm_ge hmod
   omega
 ·simp[u1M,hk]
  rw[hk] at hord hCge
  have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
   rw[IsRoot,hnode,eval_map_apply,uBQa D mid i hk,map_zero]
  have hAge:1≤((D.gj 2).map ι).rootMultiplicity (ufu i) :=
   (rootMultiplicity_pos (hmap_ne _ D.ucc)).mpr hAz
  have ha:=uApE _ _ _ hAge (by omega) hm_ge hmod
  omega
end
section
theorem u5y {x:L} (away:∀ i,ufu i≠x) (D:ubN) (k:ℕ) :
  x ∉ ufV D k:=by
 intro hx
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp hx
 exact away i e
theorem uxS (D:ubN) (k:ℕ) (i:I) :
  (uhp (ufV D k)).rootMultiplicity (ufu i)=if D.k i=k then 1 else 0:=by
 simp only[uqa,utL]
noncomputable abbrev uof (D:ubN):=(D.gj 2).map ι*(Ndom.map ι)^11
noncomputable abbrev uog (D:ubN):=(D.ResY.map ι) *
 (uhp (ufV D 0))^12*(uhp (ufV D 1))^7
theorem z43_an (D:ubN):(D.gj 2).map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
theorem z43_mn:Ndom.map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
theorem z43_fn (D:ubN):D.ResY.map ι≠0 :=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
theorem z43_ln (D:ubN):uof D≠0 :=
 mul_ne_zero (z43_an D) (pow_ne_zero _ z43_mn)
theorem z43_rn (D:ubN):uog D≠0 :=
 mul_ne_zero (mul_ne_zero (z43_fn D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _))
theorem uBQV (D:ubN) (x:L) :
  (uof D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x +
   11*(Ndom.map ι).rootMultiplicity x:=by
 unfold uof
 rw[rootMultiplicity_mul (z43_ln D),uiK _ z43_mn]
theorem uBQY (D:ubN) (x:L) :
  (uog D).rootMultiplicity x=(D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0):=by
 unfold uog
 rw[rootMultiplicity_mul (z43_rn D),rootMultiplicity_mul (mul_ne_zero (z43_fn D)
  (pow_ne_zero _ (ulM _))),uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa]
 split_ifs<;>omega
theorem uBQT {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  : ∃ H:L[X],H≠0∧uog D=uof D*H:=by
 have dv:uof D∣uog D:=by
  apply uAX8 (z43_ln D) (z43_rn D)
  intro x
  rw[uBQV,uBQY]
  by_cases h:∃ i,ufu i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[show (Ndom.map ι).rootMultiplicity (ufu i)=1 from uup i,
    mul_one]
   simp only[utL]
   have h:=(uACm S mid cap R T normal i).1
   omega
  ·push Not at h
   rw[u5P x h,ite_eq_right (u5y h D 0),
    ite_eq_right (u5y h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact (uBQX S mid R T normal x h).1
 obtain ⟨H,eq⟩:=dv
 exact ⟨H,fun hn => z43_rn D (by rw[eq,hn,mul_zero]),eq⟩
theorem u5z (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) :
  H.natDegree+2097176≤8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 have hh:=congrArg natDegree eq
 unfold uog uof at hh
 rw[natDegree_mul (mul_ne_zero (z43_fn D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _)),
  natDegree_mul (z43_fn D) (pow_ne_zero _ (ulM _)),
  natDegree_mul (z43_ln D) hn,natDegree_mul (z43_an D) (pow_ne_zero _ z43_mn),
  natDegree_pow,natDegree_pow,natDegree_pow,z43_M,urI,urI,u3S,utz,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
 have hRes:=D.uAGZ
 have hlo:=D.hWF_lo
 change 5*1048575≤D.W_F+1 at hlo
 change D.ResY.natDegree≤8*D.W_F-20*1048575+4+(D.gj 2).natDegree at hRes
 omega
theorem uAnc (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (x:L) :
  (D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity x+11*(Ndom.map ι).rootMultiplicity x +
   H.rootMultiplicity x:=by
 rw[←uBQY,←uBQV,eq,rootMultiplicity_mul (mul_ne_zero (z43_ln D) hn)]
theorem uACl (D:ubN) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (i:I) :
  (D.ResY.map ι).rootMultiplicity (ufu i) +
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0) =
  ((D.gj 2).map ι).rootMultiplicity (ufu i)+11+H.rootMultiplicity (ufu i):=by
 have h:=uAnc D hn eq (ufu i)
 simpa only [utL,show (Ndom.map ι).rootMultiplicity (ufu i)=1 from
   uup i,mul_one] using h
noncomputable abbrev z43J (D:ubN) (H:L[X]) :=
 (Ndom.map ι*(H*uhp (ufV D 1))).derivative
noncomputable abbrev z43W (D:ubN) :=
 (D.gj 2*D.gj 0).derivative.map ι
theorem uzj {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) {H:L[X]} (fac:uog D=uof D*H) :
  (z43J D H≠0)∧(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(Ndom.map ι).rootMultiplicity x +
   (z43J D H).rootMultiplicity x =
   5*(z43W D).rootMultiplicity x+(if x∈ufV D 0 then 12 else 0) +
    (if x∈ufV D 1 then 8 else 0)):=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=uoi S mid 0
 let V:=(D.gj 2*(D.A0sh 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.A0sh 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=z43W D:=by
  rw[←Polynomial.map_mul,derivative_map,hg]
 have fr':D.ResY.map ι =
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(z43W D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:z43W D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=u9K _ _ (Ndom.map ι) _ _ _ (uhp (ufV D 0))
  (uhp (ufV D 1)) H fr' g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (ulM (ufV D 0)))) (pow_ne_zero 8 (ulM (ufV D 1)))
 have jn:z43J D H≠0:=by
  intro z
  apply n
  unfold z43J at z
  rw[←eq,z,mul_zero]
 refine ⟨jn,?_⟩
 intro x
 have he:=congrArg (fun p:L[X] => p.rootMultiplicity x) eq
 have am:=mul_ne_zero (pow_ne_zero 2 (z43_an D)) (pow_ne_zero 10 z43_mn)
 rw[rootMultiplicity_mul (mul_ne_zero am jn),rootMultiplicity_mul am,
  uiK _ (z43_an D),uiK _ z43_mn,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (ulM _))),
  uiK _ w,uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa] at he
 unfold z43J
 split_ifs at he ⊢<;>omega
end
section
theorem z43_t (D:ubN):((D.gj 2).map ι).natDegree≤D.W_F-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.uh3 2
 have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[hw5] at h
 have hsub:D.W_F+1-5242875=D.W_F-5242874:=Nat.succ_sub_succ D.W_F 5242874
 exact hsub ▸ h
theorem uBQU {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap:∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x∈ufV D 1) (he:H.rootMultiplicity x=0) :
  uACn (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
 have hk:=(Finset.mem_filter.mp hi).2
 have r:=uACl D hn eq i
 have g:=(uzj S mid eq).2 (ufu i)
 have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 simp only[utL,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
 exact (uACm S mid cap R T normal i).2 hk (by omega) _ g
theorem uD17 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x ∉ ufV D 1) (he:H.rootMultiplicity x=0) :
  uACo (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x):=by
 by_cases hit:∃ i,ufu i=x
 ·obtain ⟨i,rfl⟩:=hit
  have hm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
  have hb:=mul_ne_zero hn (ulM (ufV D 1))
  have n:=mul_ne_zero z43_mn hb
  have h1:=uAlQ _ (ufu i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul hb,uqa,ite_eq_right hx,hm,he])
  exact Or.inl (h1.le.trans (Nat.zero_le _))
 ·push Not at hit
  have n0:=u5y hit D 0
  have g:=(uzj S mid eq).2 x
  have r:=uAnc D hn eq x
  simp only[u5P x hit,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
  exact (uBQX S mid R T normal x hit).2 r.symm _ g
end
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
section
open Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
section
open ubQ (uj9 ujo)
open umy
end
section
open umy ubQ
end
end
end
section
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]
section
omit [CharP F 2] in
theorem uDAX {p:F[X]} (k:ℕ) (hk:0< k)
  (dv:p∣hasseDeriv k p):hasseDeriv k p=0:=by
 by_contra ne
 have sm:=Polynomial.natDegree_hasseDeriv_le p k
 have ge:=natDegree_le_of_dvd dv ne
 exact ne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
omit [CharP F 2] in
theorem mult_pow (p:F[X]) (pn:p≠0) (x:F) (k:ℕ) :
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero => simp
 | succ k ih =>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
omit [CharP F 2] in
theorem uDIN [IsAlgClosed F] {p:F[X]} (pd:p.natDegree≠0) :
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro eq
 apply pd
 simp[natDegree,eq]
end
section
private def A (i:ℕ):=atIndex high5 (i+7)
private def B (i:ℕ):=(atIndex low5 i)^(2^7)
private def D (i:ℕ):=(atIndex high5 i)^(2^7)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
abbrev Split (S:Source F) (η:BF64 →+* F) (p:F[X]) :=
 Frame S 128 16384 (linear η high5) (linear η low5) p
end
section
omit [CharP F 2] in
theorem extract [IsAlgClosed F] (p:F[X]) (k:ℕ) (kp:0< k)
  (pn:p≠0) (h:∀ x:F,k∣p.rootMultiplicity x):∃ q:F[X],p=q^k:=by
 by_cases pd:p.natDegree=0
 ·obtain ⟨z,hz⟩:=natDegree_eq_zero.mp pd
  obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq z kp
  exact ⟨C v,by rw[←map_pow,hv,hz]⟩
 obtain ⟨x,hx⟩:=uDIN pd
 have pos:=(rootMultiplicity_pos pn).mpr hx
 have le:k≤ p.rootMultiplicity x:=Nat.le_of_dvd pos (h x)
 obtain ⟨r,hr⟩:=(le_rootMultiplicity_iff pn).mp le
 have rn:r≠0:=by intro z;apply pn;rw[hr,z,mul_zero]
 have xn:(Polynomial.X-C x)≠0:=X_sub_C_ne_zero _
 have red:r.natDegree< p.natDegree:=by
  rw[hr,natDegree_mul (pow_ne_zero _ xn) rn,natDegree_pow,natDegree_X_sub_C]
  omega
 have rh (y:F):k∣r.rootMultiplicity y:=by
  have hh:=h y
  rw[hr,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ xn) rn),mult_pow _ xn] at hh
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
 obtain ⟨s,hs⟩:=extract r k kp rn rh
 exact ⟨(Polynomial.X-C x)*s,by rw[mul_pow,←hs,hr]⟩
termination_by p.natDegree
omit [CharP F 2] in
theorem uDGt (a b:F[X]) (an:a≠0) :
  ∃ (g u v:F[X]),g≠0∧u≠0∧IsCoprime u v∧a=g*u∧b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have ng:g≠0:=ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
 have ea:a=g*u:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
 have eb:b=g*v:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
 have gn:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [←ea]))
 exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩
def PowerPair (a b:F[X]):Prop :=
 ∃ (g d w:F[X]),g≠0∧d≠0∧IsCoprime d w∧a=g*d^128∧b=g*w^128
omit [CharP F 2] in
theorem PowerPair.orders {a b:F[X]} (h:PowerPair a b) (bn:b≠0) (x:F) :
  a.rootMultiplicity x % 128=b.rootMultiplicity x % 128:=by
 obtain ⟨g,d,w,gn,dn,_,ha,hb⟩:=h
 have wn:w≠0:=by intro z;apply bn;rw[hb,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
 rw[ha,hb,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),
  rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ wn)),mult_pow _ dn,mult_pow _ wn]
 omega
end
section
theorem uCel [IsAlgClosed F] (u v:F[X]) (un:u≠0) (vn:v≠0)
  (cop:IsCoprime u v) (eq:v*u.derivative+u*v.derivative=0) :
  ∃ r s:F[X],u=r^2∧v=s^2:=by
 have up:u.derivative=0:=by
  rw[←hasseDeriv_one]
  apply uDAX _ (by decide)
  apply cop.dvd_of_dvd_mul_left
  refine ⟨-v.derivative,?_⟩
  rw[hasseDeriv_one]
  linear_combination eq
 have vp:v.derivative=0:=by
  rw[up,mul_zero,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left un
 have sq (p:F[X]) (pn:p≠0) (dp:p.derivative=0):∃ q,p=q^2:=by
  apply extract p _ (by decide) pn
  intro x
  refine uAV1 x p 1 pn (by simp) 1 ?_
  intro i hi
  have iz:i=0:=by omega
  rw[iz,pow_zero,hasseD,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
 obtain ⟨r,hr⟩:=sq u un up
 obtain ⟨s,hs⟩:=sq v vn vp
 exact ⟨r,s,hr,hs⟩
theorem pair_frob [IsAlgClosed F] (J D:F[X]) (jn:J≠0) (dn:D≠0)
  (k:ℕ) (hz:∀ i,i<k → hasseD (2^i) J D=0) :
  ∃ g u v:F[X],g≠0∧u≠0∧v≠0∧IsCoprime u v ∧
    J=g*u^(2^k)∧D=g*v^(2^k):=by
 induction k with
 | zero =>
  obtain ⟨g,u,v,gn,un,cop,hj,hd⟩:=uDGt J D jn
  have vn:v≠0:=by intro n;apply dn;rw[hd,n,mul_zero]
  exact ⟨g,u,v,gn,un,vn,cop,by simpa using hj,by simpa using hd⟩
 | succ k ih =>
  obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=ih (fun i hi => hz i (by omega))
  have top:=hz k (by omega)
  rw[hasseD,hj,hd,mul_comm g (u^_),mul_comm g (v^_),u2a u g k _ le_rfl,
   u2a v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at top
  have root:(v*u.derivative+u*v.derivative)^(2^k)=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination top -
    u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  have eq:=eq_zero_of_pow_eq_zero root
  obtain ⟨r,s,hr,hs⟩:=uCel u v un vn cop eq
  have rn:r≠0:=by intro z;apply un;rw[hr,z,_root_.sq,zero_mul]
  have sn:s≠0:=by intro z;apply vn;rw[hs,z,_root_.sq,zero_mul]
  rw[hr,hs] at cop
  refine ⟨g,r,s,gn,rn,sn,(IsCoprime.pow_iff (by decide) (by decide)).mp cop,?_,?_⟩
  ·rw[hj,hr,←pow_mul,pow_succ']
  ·rw[hd,hs,←pow_mul,pow_succ']
end
section
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
structure Link (S:Source F) (a b c Zp W:F[X]):Prop where
 an:a≠0
 bn:b≠0
 cn:c≠0
 zn:Zp≠0
 wn:W≠0
 da:a.natDegree≤900
 db:b.natDegree≤900
 dc:c.natDegree≤900
 az:Zp=a*S.U+b*S.e^(2^7)
 bw:W*S.e^(2^7)=a*S.J+c*S.e
 eqZ:Zp*S.J= -(c*S.e*S.U)
 eqW:W*S.U= -(b*S.J)
 eqP:Zp*W=b*c*S.e
 large:15104≤ S.U.natDegree
variable {a b c Zp W:F[X]}
end
section
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
end
section
variable {F:Type} [Field F] [CharP F 2]
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def Joint (S:Source F) (R:Finset F):Prop:=
 ∀ x∈R,S.J.eval x=0∧S.U.eval x=0∧S.e.eval x≠0
omit [CharP F 2] in
theorem vanish_on (r:F[X]) (R:Finset F)
  (small:r.natDegree<R.card) (z: ∀ x∈R,r.eval x=0):r=0:=by
 by_contra rn
 have sub:R ⊆ r.roots.toFinset:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots rn).mpr (z x hx))
 have cut:=(Finset.card_le_card sub).trans
  ((Multiset.toFinset_card_le _).trans (card_roots' r))
 omega
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
omit [CharP F 2] in
theorem uD2e (S:Source F) (c k M:ℕ)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree≤S.J.natDegree) (dv:(S.e^S.ℓ).natDegree≤S.U.natDegree)
  (ind: ∀ (w:Bool × Bool × Fin (k+1)→F),w≠0 →
    (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0)
  (low:3≤ S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=square S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k) (P z):=by
  have a:Packed S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val≤c+k by omega)
 have top (z):(P z).natDegree≤S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  ·rw[natDegree_X_pow];omega
 have count':(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,cut⟩:=interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
  ind low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
theorem cut_card {M:ℕ} (a:Cut S M) {R:Finset F} (rt:Joint S R):R.card≤ M:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a
 have cut (x:F) (hx:x∈R):r≤q.rootMultiplicity x:=by
  obtain ⟨j,u,e⟩:=rt x hx
  apply (le_rootMultiplicity_iff qn).mpr
  have d:=Universal.mul S r q eq (RingHom.id F) x
   (by simpa using j) (by simpa using u) (by simpa using e)
  simpa using d
 have a:=(Finset.sum_le_sum cut).trans (uj9 q R)
 rw[Finset.sum_const,smul_eq_mul] at a
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))
end
section
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
