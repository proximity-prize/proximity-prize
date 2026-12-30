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
def ZN:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369]
theorem unQ:ZN.length<=6+1/\ pI ZN 6 ≠ 0:=by decide+kernel
def AHY:List BF64:=[HE 14420655465752952238,HE 4710471732561905925,HE 10831700162888645672,HE 12520946048692256141,HE 6499741950313146293,HE 3163616784797158899,HE 8108592117424070881,HE 16764069514853605424,HE 15602645750351760181,HE 10193398186043413672,HE 11578650651619446560,HE 11082109901165224450,HE 644677884509234062,HE 4824954489184847634,1]
theorem uhw:AHY.length<=14+1/\ pI AHY 14 ≠ 0:=by decide+kernel
private theorem P8:Ai1=plus ZN (shift 7 AHY):=by decide+kernel
theorem CRg:LY=linear emb ZN+(linear emb AHY)^(2^7):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,P8,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
private theorem P9:Ai1=plus ABx (shift 8 AAZ):=by decide+kernel
theorem Ci1:LY=linear emb ABx+(linear emb AAZ)^(2^8):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,P9,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
section
def FsD:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 6968005807143142718,HE 6599959795977431681,HE 6318006798845402184,HE 9920348466408400594,HE 12386826283731707369,HE 2627256842609167987,HE 16505615542411941983,HE 2605943247650469149,HE 6281003321732852859,HE 92055202510182831]
def EHx:List BF64:=[HE 2774053160146792314,HE 8031593149098091057,HE 1626954117443241611,HE 6945055332103790914,HE 9896383770254419902,HE 16930338137087454346,HE 9184863446473525817,HE 16213640378404798014,HE 18050574894283569328,1]
private theorem P7:Ai1=plus FsD (shift 12 EHx):=by decide+kernel
theorem Rfj:LY=linear emb FsD+(linear emb EHx)^(2^12):=by
 have t:=DnC (φ:=C) 21 le_rfl (X:Fld[X])
 rw[Dmq,P7,Agc,BXK,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def LL:List BF64:=[HE 15106501456131604877,HE 16495366075478174036,HE 11574401892022233803,HE 2108078730378459559,HE 11438190535924210690,HE 15275790936761994251,HE 8469060716251034310,HE 12063681978009456417,HE 8515907019988231526,HE 5635760456252365029,HE 12412441098559120999]
private theorem Nn:combine 2 (HE 1) (HE 92055202510182831) FsD EHx=LL++List.replicate 1 0:=by decide+kernel
private def LP:List BF64:=[HE 15106501456131604877,HE 7124804034204327684,HE 3234641838310750879,HE 9433053213226626093,HE 4325410607961985624,HE 13832377014660227425,HE 9897450749005147222,HE 8817285262794231202,HE 11919089773744121040,HE 1111810239747428149]
private theorem Nr:combine 1 (HE 1) (HE 12412441098559120999) LL EHx=LP++List.replicate 1 0:=by decide+kernel
private def K5:List BF64:=[HE 11579477031882040919,HE 17360612124067773409,HE 3797436788002331968,HE 13487322730764239111,HE 7055588858752974632,HE 9070047192346661771,HE 17526184174358562435,HE 11840774068290235230,HE 12961414941658779264]
private theorem N6:combine 0 (HE 1) (HE 1111810239747428149) LP EHx=K5++List.replicate 1 0:=by decide+kernel
private def Lq:List BF64:=[HE 14902943033509586186,HE 13797141072923418356,HE 4944842786214453160,HE 2007571657942919189,HE 13558017685939116038,HE 11758972932360618947,HE 11284361489917888672,HE 3908569931081327986,HE 7766647661374004176]
private theorem N7:combine 1 (HE 17811767336050898589) (HE 1) EHx K5=Lq++List.replicate 1 0:=by decide+kernel
private def K6:List BF64:=[HE 10653401315805079864,HE 17456263073716726999,HE 15838640618491087408,HE 692652909312153618,HE 1979597791382204002,HE 11037417051152128585,HE 10552502876277498381,HE 11409570852173069963]
private theorem N8:combine 0 (HE 12961414941658779264) (HE 7766647661374004176) Lq K5=K6++List.replicate 1 0:=by decide+kernel
private def Ls:List BF64:=[HE 9926005949493934419,HE 18090284580025002531,HE 466497180568729894,HE 14340569901356207211,HE 10755566916232857102,HE 4384081159749788811,HE 3462783209426229395,HE 16548571530320616105]
private theorem N9:combine 1 (HE 14778771677170118772) (HE 12961414941658779264) K5 K6=Ls++List.replicate 1 0:=by decide+kernel
private def K7:List BF64:=[HE 11197720745953492859,HE 2235277437319214854,HE 6152668505707452235,HE 290874265094782238,HE 15271731085557254782,HE 16209667634290487131,HE 11000268974075111052]
private theorem NL:combine 0 (HE 11409570852173069963) (HE 16548571530320616105) Ls K6=K7++List.replicate 1 0:=by decide+kernel
private def Lw:List BF64:=[HE 1218505136521308399,HE 10484223484821529908,HE 7038505555832668223,HE 18281194298149350427,HE 17082541683468548578,HE 14577270053302096649,HE 9789378885795694530]
private theorem On:combine 1 (HE 11279194427220422097) (HE 11409570852173069963) K6 K7=Lw++List.replicate 1 0:=by decide+kernel
private def K8:List BF64:=[HE 9648753053925498673,HE 6560081467284649759,HE 11638172211914379532,HE 18357219537349130137,HE 17125401210568660849,HE 17988623407375778777]
private theorem P5:combine 0 (HE 11000268974075111052) (HE 9789378885795694530) Lw K7=K8++List.replicate 1 0:=by decide+kernel
private def Lx:List BF64:=[HE 2863179423434439215,HE 9724984166955498838,HE 12479630699809232925,HE 2668732703780546686,HE 4275617587294419153,HE 3900528810415749755]
private theorem P6:combine 1 (HE 1574564357611256348) (HE 11000268974075111052) K7 K8=Lx++List.replicate 1 0:=by decide+kernel
private def K2:List BF64:=[HE 9108607607494433800,HE 474442185236120812,HE 12333471540327899469,HE 4739889345649281520,HE 2894309947108183271]
private theorem Nt:combine 0 (HE 17988623407375778777) (HE 3900528810415749755) Lx K8=K2++List.replicate 1 0:=by decide+kernel
private def LR:List BF64:=[HE 14774922568411780327,HE 11908034960259720339,HE 5658127925660448160,HE 13030502387401586416,HE 3039074390627488984]
private theorem Nz:combine 1 (HE 4505141897472348946) (HE 17988623407375778777) K8 K2=LR++List.replicate 1 0:=by decide+kernel
private def K3:List BF64:=[HE 18149698032873847905,HE 17211414058697298123,HE 4144920916635827874,HE 2099366104733923130]
private theorem O0:combine 0 (HE 2894309947108183271) (HE 3039074390627488984) LR K2=K3++List.replicate 1 0:=by decide+kernel
private def Lg:List BF64:=[HE 15676750667439580677,HE 12976673097829699270,HE 3677181656200922041,HE 4158727106741047420]
private theorem O2:combine 1 (HE 594308217286731935) (HE 2894309947108183271) K2 K3=Lg++List.replicate 1 0:=by decide+kernel
private def K4:List BF64:=[HE 7828194763663490404,HE 15800407742037503785,HE 1113633499674186179]
private theorem N0:combine 0 (HE 2099366104733923130) (HE 4158727106741047420) Lg K3=K4++List.replicate 1 0:=by decide+kernel
private def Ln:List BF64:=[HE 10731328771540574292,HE 1352771873953751502,HE 14052102283484052147]
private theorem N1:combine 1 (HE 5121374416809304501) (HE 2099366104733923130) K3 K4=Ln++List.replicate 1 0:=by decide+kernel
private def Kj:List BF64:=[HE 4850549991168089363,HE 3596471797603527668]
private theorem N2:combine 0 (HE 1113633499674186179) (HE 14052102283484052147) Ln K4=Kj++List.replicate 1 0:=by decide+kernel
private def Lo:List BF64:=[HE 3317653127565298790,HE 12037782153829849111]
private theorem N4:combine 1 (HE 3966628451040187303) (HE 1113633499674186179) K4 Kj=Lo++List.replicate 1 0:=by decide+kernel
private def M9:List BF64:=[HE 2627299341764893037]
private theorem N5:combine 0 (HE 3596471797603527668) (HE 12037782153829849111) Lo Kj=M9++List.replicate 1 0:=by decide+kernel
theorem SLz {E:Type*} [Field E] [CharP E 2] (ι:BF64→+*E)
  (x:E) (Mx:leval ι FsD x=0) (K9:leval ι EHx x=0):x=0:=by
 have MZ:=Akr ι 2 1 (HE 1) (HE 92055202510182831) LL Nn Mx K9
 have Mc:=Akr ι 1 1 (HE 1) (HE 12412441098559120999) LP Nr MZ K9
 have L8:=Akr ι 0 1 (HE 1) (HE 1111810239747428149) K5 N6 Mc K9
 have Md:=Akr ι 1 1 (HE 17811767336050898589) (HE 1) Lq N7 K9 L8
 have L9:=Akr ι 0 1 (HE 12961414941658779264) (HE 7766647661374004176) K6 N8 Md L8
 have Mo:=Akr ι 1 1 (HE 14778771677170118772) (HE 12961414941658779264) Ls N9 L8 L9
 have LC:=Akr ι 0 1 (HE 11409570852173069963) (HE 16548571530320616105) K7 NL Mo L9
 have Mp:=Akr ι 1 1 (HE 11279194427220422097) (HE 11409570852173069963) Lw On L9 LC
 have LI:=Akr ι 0 1 (HE 11000268974075111052) (HE 9789378885795694530) K8 P5 Mp LC
 have Mr:=Akr ι 1 1 (HE 1574564357611256348) (HE 11000268974075111052) Lx P6 LC LI
 have L5:=Akr ι 0 1 (HE 17988623407375778777) (HE 3900528810415749755) K2 Nt Mr LI
 have MM:=Akr ι 1 1 (HE 4505141897472348946) (HE 17988623407375778777) LR Nz LI L5
 have L6:=Akr ι 0 1 (HE 2894309947108183271) (HE 3039074390627488984) K3 O0 MM L5
 have MN:=Akr ι 1 1 (HE 594308217286731935) (HE 2894309947108183271) Lg O2 L5 L6
 have L7:=Akr ι 0 1 (HE 2099366104733923130) (HE 4158727106741047420) K4 N0 MN L6
 have MP:=Akr ι 1 1 (HE 5121374416809304501) (HE 2099366104733923130) Ln N1 L6 L7
 have M5:=Akr ι 0 1 (HE 1113633499674186179) (HE 14052102283484052147) Kj N2 MP L7
 have MT:=Akr ι 1 1 (HE 3966628451040187303) (HE 1113633499674186179) Lo N4 L7 M5
 have M8:=Akr ι 0 1 (HE 3596471797603527668) (HE 12037782153829849111) M9 N5 MT M5
 have nz:ι (HE 2627299341764893037)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (HE 2627299341764893037)*x+0=0 at M8
 exact (mul_eq_zero.mp (by simpa using M8:ι (HE 2627299341764893037)*x=0)).resolve_left nz
end
end ProximityPrize.SubmissionBinaryLower.ucw
end
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem GBA {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (i:I):
  let A:=((D.gj 2).map ι).rootMultiplicity (ufu i)
  let f:=(D.APd.map ι).rootMultiplicity (ufu i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (ufu i)
  (A+11+u1M D i<=f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0))/\
  (D.k i=1 ->f=A+4 ->∀ m,2*A+10+m=5*w+8 ->FWr A m):=by
 dsimp only
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨Axs,Brw,h1,CdD⟩:=hu
 have BdI:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.AlS (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[BdI]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.AlS (D.y i) 2).comp (X ^ 2)).map ι:=
  u8D (D.upQ i 2).1
 have AdN:=GAK S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have DE2:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[<-map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[BdI]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have Csx:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
  A2P _ (uoi S mid (D.y i)).2.2.2.1
 have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
 have Abb:=Kw i
 let ZJ (i:I):=D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have BVB:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
 rcases BVB with hk | hk | hk | hk
 .simp[u1M,hk]
  have ha:=MtO _ _ _ Brw
  rw[hk] at AdN
  omega
 .simp[u1M,hk]
  rw[hk] at AdN Csw
  have ha:=MtP _ _ _ (by omega) Brw Axs h1
  refine ⟨by omega,?_⟩
  intro hf m hm
  exact SeW _ _ _ _ _ Axs Brw h1 CdD (by omega) (by omega) hf (by simpa using hm)
 .simp[u1M,hk]
  rw[hk] at AdN Csw
  by_cases he:ZJ i
  .rw[ite_eq_left he.2]
   have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
    rw[IsRoot,BdI,eval_map_apply,Jsr D mid i he.2,map_zero]
   have FRb:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
    (rootMultiplicity_pos (A2P _ D.ucc)).mpr hAz
   have ha:=MtR _ _ _ FRb (by omega) Brw Axs
   omega
  .rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z=>he ⟨hk,z⟩)]
   have ha:=MtQ _ _ _ (by omega) Brw Axs
   omega
 .simp[u1M,hk]
  rw[hk] at AdN Csw
  have hAz:((D.gj 2).map ι).IsRoot (ufu i):=by
   rw[IsRoot,BdI,eval_map_apply,M7H D mid i hk,map_zero]
  have FRb:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
   (rootMultiplicity_pos (A2P _ D.ucc)).mpr hAz
  have ha:=MtS _ _ _ FRb (by omega) Brw Axs
  omega
end
section
theorem u5y {x:L} (away:∀ i,ufu i≠x) (D:Mt) (k:ℕ):
  x ∉ ufV D k:=by
 intro hx
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp hx
 exact away i e
theorem uxS (D:Mt) (k:ℕ) (i:I):
  (uhp (ufV D k)).rootMultiplicity (ufu i)=if D.k i=k then 1 else 0:=by
 simp only[uqa,utL]
noncomputable abbrev uof (D:Mt):=(D.gj 2).map ι*(LY.map ι)^11
noncomputable abbrev uog (D:Mt):=(D.APd.map ι)*
 (uhp (ufV D 0))^12*(uhp (ufV D 1))^7
theorem DP8 (D:Mt):(D.gj 2).map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
theorem CHK:LY.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr FDL
theorem FIj (D:Mt):D.APd.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.CLi
theorem HbD (D:Mt):uof D≠0:=
 mul_ne_zero (DP8 D) (pow_ne_zero _ CHK)
theorem Inl (D:Mt):uog D≠0:=
 mul_ne_zero (mul_ne_zero (FIj D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _))
theorem M7C (D:Mt) (x:L):
  (uof D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x+
   11*(LY.map ι).rootMultiplicity x:=by
 unfold uof
 rw[rootMultiplicity_mul (HbD D),uiK _ CHK]
theorem M7F (D:Mt) (x:L):
  (uog D).rootMultiplicity x=(D.APd.map ι).rootMultiplicity x+
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0):=by
 unfold uog
 rw[rootMultiplicity_mul (Inl D),rootMultiplicity_mul (mul_ne_zero (FIj D)
  (pow_ne_zero _ (ulM _))),uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa]
 split_ifs<;>omega
theorem M7A {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  :∃ H:L[X],H≠0/\uog D=uof D*H:=by
 have dv:uof D∣uog D:=by
  apply IDh (HbD D) (Inl D)
  intro x
  rw[M7C,M7F]
  by_cases h:∃ i,ufu i=x
  .obtain ⟨i,rfl⟩:=h
   rw[show (LY.map ι).rootMultiplicity (ufu i)=1 from uup i,
    mul_one]
   simp only[utL]
   have h:=(GBA S mid Kw R T normal i).1
   omega
  .push Not at h
   rw[u5P x h,ite_eq_right (u5y h D 0),
    ite_eq_right (u5y h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact (M7E S mid R T normal x h).1
 obtain ⟨H,eq⟩:=dv
 exact ⟨H,fun hn=>Inl D (by rw[eq,hn,mul_zero]),eq⟩
theorem u5z (D:Mt) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H):
  H.natDegree+2097176<=8*(D.Mg-5242874)+12*D.n0+7*D.n1:=by
 have hh:=congrArg natDegree eq
 unfold uog uof at hh
 rw[natDegree_mul (mul_ne_zero (FIj D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _)),
  natDegree_mul (FIj D) (pow_ne_zero _ (ulM _)),
  natDegree_mul (HbD D) hn,natDegree_mul (DP8 D) (pow_ne_zero _ CHK),
  natDegree_pow,natDegree_pow,natDegree_pow,DcP,urI,urI,u3S,utz,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
 have D7H:=D.G3F
 have hlo:=D.ARc
 change 5*1048575<=D.Mg+1 at hlo
 change D.APd.natDegree<=8*D.Mg-20*1048575+4+(D.gj 2).natDegree at D7H
 omega
theorem Jsm (D:Mt) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (x:L):
  (D.APd.map ι).rootMultiplicity x+
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0)=
  ((D.gj 2).map ι).rootMultiplicity x+11*(LY.map ι).rootMultiplicity x+
   H.rootMultiplicity x:=by
 rw[<-M7F,<-M7C,eq,rootMultiplicity_mul (mul_ne_zero (HbD D) hn)]
theorem GA9 (D:Mt) {H:L[X]} (hn:H≠0)
  (eq:uog D=uof D*H) (i:I):
  (D.APd.map ι).rootMultiplicity (ufu i)+
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0)=
  ((D.gj 2).map ι).rootMultiplicity (ufu i)+11+H.rootMultiplicity (ufu i):=by
 have h:=Jsm D hn eq (ufu i)
 simpa only [utL,show (LY.map ι).rootMultiplicity (ufu i)=1 from
   uup i,mul_one] using h
noncomputable abbrev B3G (D:Mt) (H:L[X]):=
 (LY.map ι*(H*uhp (ufV D 1))).derivative
noncomputable abbrev DKn (D:Mt):=
 (D.gj 2*D.gj 0).derivative.map ι
theorem uzj {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) {H:L[X]} (fac:uog D=uof D*H):
  (B3G D H≠0)/\(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(LY.map ι).rootMultiplicity x+
   (B3G D H).rootMultiplicity x=
   5*(DKn D).rootMultiplicity x+(if x∈ufV D 0 then 12 else 0)+
    (if x∈ufV D 1 then 8 else 0)):=by
 obtain ⟨_,hg,wn,_,_,fr⟩:=uoi S mid 0
 let V:=(D.gj 2*(D.AlS 0 0).comp (X^2)+
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.AlS 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=DKn D:=by
  rw[<-Polynomial.map_mul,derivative_map,hg]
 have PL:D.APd.map ι=
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(DKn D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:DKn D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have eq:=u9K _ _ (LY.map ι) _ _ _ (uhp (ufV D 0))
  (uhp (ufV D 1)) H PL g fac
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (ulM (ufV D 0)))) (pow_ne_zero 8 (ulM (ufV D 1)))
 have jn:B3G D H≠0:=by
  intro z
  apply n
  unfold B3G at z
  rw[<-eq,z,mul_zero]
 refine ⟨jn,?_⟩
 intro x
 have he:=congrArg (fun p:L[X]=>p.rootMultiplicity x) eq
 have am:=mul_ne_zero (pow_ne_zero 2 (DP8 D)) (pow_ne_zero 10 CHK)
 rw[rootMultiplicity_mul (mul_ne_zero am jn),rootMultiplicity_mul am,
  uiK _ (DP8 D),uiK _ CHK,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (ulM _))),
  uiK _ w,uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa] at he
 unfold B3G
 split_ifs at he ⊢<;>omega
end
section
theorem HhE (D:Mt):((D.gj 2).map ι).natDegree<=D.Mg-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.uh3 2
 have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[hw5] at h
 have AQ2:D.Mg+1-5242875=D.Mg-5242874:=Nat.succ_sub_succ D.Mg 5242874
 exact AQ2 ▸ h
theorem M7B {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x∈ufV D 1) (he:H.rootMultiplicity x=0):
  FWr (((D.gj 2).map ι).rootMultiplicity x) ((B3G D H).rootMultiplicity x):=by
 obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
 have hk:=(Finset.mem_filter.mp hi).2
 have r:=GA9 D hn eq i
 have g:=(uzj S mid eq).2 (ufu i)
 have hm:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
 simp only[utL,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
 exact (GBA S mid Kw R T normal i).2 hk (by omega) _ g
theorem SeY {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (x:L) (hx:x ∉ ufV D 1) (he:H.rootMultiplicity x=0):
  GBB (((D.gj 2).map ι).rootMultiplicity x) ((B3G D H).rootMultiplicity x):=by
 by_cases UZ:∃ i,ufu i=x
 .obtain ⟨i,rfl⟩:=UZ
  have hm:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
  have hb:=mul_ne_zero hn (ulM (ufV D 1))
  have n:=mul_ne_zero CHK hb
  have h1:=JrT _ (ufu i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul hb,uqa,ite_eq_right hx,hm,he])
  exact Or.inl (h1.le.trans (Nat.zero_le _))
 .push Not at UZ
  have n0:=u5y UZ D 0
  have g:=(uzj S mid eq).2 x
  have r:=Jsm D hn eq x
  simp only[u5P x UZ,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
  exact (M7E S mid R T normal x UZ).2 r.symm _ g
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
theorem Sfq {p:F[X]} (k:ℕ) (hk:0<k)
  (dv:p∣hasseDeriv k p):hasseDeriv k p=0:=by
 by_contra ne
 have sm:=Polynomial.natDegree_hasseDeriv_le p k
 have ge:=natDegree_le_of_dvd dv ne
 exact ne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
omit [CharP F 2] in
theorem DPS (p:F[X]) (pn:p≠0) (x:F) (k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
omit [CharP F 2] in
theorem Sjy [IsAlgClosed F] {p:F[X]} (pd:p.natDegree≠0):
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro eq
 apply pd
 simp[natDegree,eq]
end
section
private def A (i:ℕ):=pI AHY (i+7)
private def B (i:ℕ):=(pI ZN i)^(2^7)
private def D (i:ℕ):=(pI AHY i)^(2^7)
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
abbrev Split (S:Source F) (η:BF64→+*F) (p:F[X]):=
 Frame S 128 16384 (linear η AHY) (linear η ZN) p
end
section
omit [CharP F 2] in
theorem extract [IsAlgClosed F] (p:F[X]) (k:ℕ) (kp:0<k)
  (pn:p≠0) (h:∀ x:F,k∣p.rootMultiplicity x):∃ q:F[X],p=q^k:=by
 by_cases pd:p.natDegree=0
 .obtain ⟨z,hz⟩:=natDegree_eq_zero.mp pd
  obtain ⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq z kp
  exact ⟨C v,by rw[<-map_pow,hv,hz]⟩
 obtain ⟨x,hx⟩:=Sjy pd
 have pos:=(rootMultiplicity_pos pn).mpr hx
 have le:k<=p.rootMultiplicity x:=Nat.le_of_dvd pos (h x)
 obtain ⟨r,hr⟩:=(le_rootMultiplicity_iff pn).mp le
 have rn:r≠0:=by intro z;apply pn;rw[hr,z,mul_zero]
 have xn:(Polynomial.X-C x)≠0:=X_sub_C_ne_zero _
 have red:r.natDegree<p.natDegree:=by
  rw[hr,natDegree_mul (pow_ne_zero _ xn) rn,natDegree_pow,natDegree_X_sub_C]
  omega
 have rh (y:F):k∣r.rootMultiplicity y:=by
  have hh:=h y
  rw[hr,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ xn) rn),DPS _ xn] at hh
  exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
 obtain ⟨s,hs⟩:=extract r k kp rn rh
 exact ⟨(Polynomial.X-C x)*s,by rw[mul_pow,<-hs,hr]⟩
termination_by p.natDegree
omit [CharP F 2] in
theorem SjE (a b:F[X]) (an:a≠0):
  ∃ (g u v:F[X]),g≠0/\u≠0/\IsCoprime u v/\a=g*u/\b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have ng:g≠0:=ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
 have ea:a=g*u:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
 have eb:b=g*v:=(EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
 have gn:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [<-ea]))
 exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩
def LIA (a b:F[X]):Prop:=
 ∃ (g d w:F[X]),g≠0/\d≠0/\IsCoprime d w/\a=g*d^128/\b=g*w^128
omit [CharP F 2] in
theorem LIA.orders {a b:F[X]} (h:LIA a b) (bn:b≠0) (x:F):
  a.rootMultiplicity x % 128=b.rootMultiplicity x % 128:=by
 obtain ⟨g,d,w,gn,dn,_,ha,hb⟩:=h
 have wn:w≠0:=by intro z;apply bn;rw[hb,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
 rw[ha,hb,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),
  rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ wn)),DPS _ dn,DPS _ wn]
 omega
end
section
theorem SVt [IsAlgClosed F] (u v:F[X]) (un:u≠0) (vn:v≠0)
  (WU:IsCoprime u v) (eq:v*u.derivative+u*v.derivative=0):
  ∃ r s:F[X],u=r^2/\v=s^2:=by
 have up:u.derivative=0:=by
  rw[<-hasseDeriv_one]
  apply Sfq _ (by decide)
  apply WU.dvd_of_dvd_mul_left
  refine ⟨-v.derivative,?_⟩
  rw[hasseDeriv_one]
  linear_combination eq
 have vp:v.derivative=0:=by
  rw[up,mul_zero,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left un
 have sq (p:F[X]) (pn:p≠0) (dp:p.derivative=0):∃ q,p=q^2:=by
  apply extract p _ (by decide) pn
  intro x
  refine ICR x p 1 pn (by simp) 1 ?_
  intro i hi
  have iz:i=0:=by omega
  rw[iz,pow_zero,AFK,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
 obtain ⟨r,hr⟩:=sq u un up
 obtain ⟨s,hs⟩:=sq v vn vp
 exact ⟨r,s,hr,hs⟩
theorem Ojb [IsAlgClosed F] (J D:F[X]) (jn:J≠0) (dn:D≠0)
  (k:ℕ) (hz:∀ i,i<k ->AFK (2^i) J D=0):
  ∃ g u v:F[X],g≠0/\u≠0/\v≠0/\IsCoprime u v/\
    J=g*u^(2^k)/\D=g*v^(2^k):=by
 induction k with
 | zero=>
  obtain ⟨g,u,v,gn,un,WU,hj,hd⟩:=SjE J D jn
  have vn:v≠0:=by intro n;apply dn;rw[hd,n,mul_zero]
  exact ⟨g,u,v,gn,un,vn,WU,by simpa using hj,by simpa using hd⟩
 | succ k ih=>
  obtain ⟨g,u,v,gn,un,vn,WU,hj,hd⟩:=ih (fun i hi=>hz i (by omega))
  have top:=hz k (by omega)
  rw[AFK,hj,hd,mul_comm g (u^_),mul_comm g (v^_),u2a u g k _ le_rfl,
   u2a v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at top
  have root:(v*u.derivative+u*v.derivative)^(2^k)=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination top -
    u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  have eq:=eq_zero_of_pow_eq_zero root
  obtain ⟨r,s,hr,hs⟩:=SVt u v un vn WU eq
  have rn:r≠0:=by intro z;apply un;rw[hr,z,_root_.sq,zero_mul]
  have sn:s≠0:=by intro z;apply vn;rw[hs,z,_root_.sq,zero_mul]
  rw[hr,hs] at WU
  refine ⟨g,r,s,gn,rn,sn,(IsCoprime.pow_iff (by decide) (by decide)).mp WU,?_,?_⟩
  .rw[hj,hr,<-pow_mul,pow_succ']
  .rw[hd,hs,<-pow_mul,pow_succ']
end
section
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
structure ATM (S:Source F) (a b c Zp W:F[X]):Prop where
 an:a≠0
 bn:b≠0
 cn:c≠0
 zn:Zp≠0
 wn:W≠0
 da:a.natDegree<=900
 db:b.natDegree<=900
 dc:c.natDegree<=900
 az:Zp=a*S.U+b*S.e^(2^7)
 bw:W*S.e^(2^7)=a*S.J+c*S.e
 eqZ:Zp*S.J= -(c*S.e*S.U)
 eqW:W*S.U= -(b*S.J)
 eqP:Zp*W=b*c*S.e
 ZU:15104<=S.U.natDegree
variable {a b c Zp W:F[X]}
end
section
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
end
section
variable {F:Type} [Field F] [CharP F 2]
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def A0L (S:Source F) (R:Finset F):Prop:=
 ∀ x∈R,S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0
omit [CharP F 2] in
theorem Dzu (r:F[X]) (R:Finset F)
  (small:r.natDegree<R.card) (z:∀ x∈R,r.eval x=0):r=0:=by
 by_contra rn
 have sub:R ⊆ r.roots.toFinset:=by
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots rn).mpr (z x hx))
 have MG:=(Finset.card_le_card sub).trans
  ((Multiset.toFinset_card_le _).trans (card_roots' r))
 omega
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
theorem BMD {M:ℕ} (a:Cut S M) {R:Finset F} (rt:A0L S R):R.card<=M:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a
 have MG (x:F) (hx:x∈R):r<=q.rootMultiplicity x:=by
  obtain ⟨j,u,e⟩:=rt x hx
  apply (le_rootMultiplicity_iff qn).mpr
  have d:=Cwz.mul S r q eq (RingHom.id F) x
   (by simpa using j) (by simpa using u) (by simpa using e)
  simpa using d
 have a:=(Finset.sum_le_sum MG).trans (uj9 q R)
 rw[Finset.sum_const,smul_eq_mul] at a
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))
end
section
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
