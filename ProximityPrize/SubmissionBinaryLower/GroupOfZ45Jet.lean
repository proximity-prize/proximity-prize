import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.Z43Native
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def Cz:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369]
lemma unQ:Cz.length<=6+1/\Gg Cz 6≠0:=by decide+kernel
def Kl:List BF64:=[iU 14420655465752952238,iU 4710471732561905925,iU 10831700162888645672,iU 12520946048692256141,iU 6499741950313146293,iU 3163616784797158899,iU 8108592117424070881,iU 16764069514853605424,iU 15602645750351760181,iU 10193398186043413672,iU 11578650651619446560,iU 11082109901165224450,iU 644677884509234062,iU 4824954489184847634,1]
lemma uhw:Kl.length<=14+1/\Gg Kl 14≠0:=by decide+kernel
private lemma mlH:aou=plus Cz (shift 7 Kl):=by decide+kernel
lemma aHq:jF=linear emb Cz+(linear emb Kl)^(2^7):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,mlH,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
end
section
private lemma mlI:aou=plus Ih (shift 8 FY):=by decide+kernel
lemma aLI:jF=linear emb Ih+(linear emb FY)^(2^8):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,mlI,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
end
section
def aLX:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149,iU 6281003321732852859,iU 92055202510182831]
def aHo:List BF64:=[iU 2774053160146792314,iU 8031593149098091057,iU 1626954117443241611,iU 6945055332103790914,iU 9896383770254419902,iU 16930338137087454346,iU 9184863446473525817,iU 16213640378404798014,iU 18050574894283569328,1]
private lemma mlF:aou=plus aLX (shift 12 aHo):=by decide+kernel
lemma fxU:jF=linear emb aLX+(linear emb aHo)^(2^12):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,mlF,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
private def frD:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 11574401892022233803,iU 2108078730378459559,iU 11438190535924210690,iU 15275790936761994251,iU 8469060716251034310,iU 12063681978009456417,iU 8515907019988231526,iU 5635760456252365029,iU 12412441098559120999]
private lemma llS:combine 2 (iU 1) (iU 92055202510182831) aLX aHo=frD ++ List.replicate 1 0:=by decide+kernel
private def frE:List BF64:=[iU 15106501456131604877,iU 7124804034204327684,iU 3234641838310750879,iU 9433053213226626093,iU 4325410607961985624,iU 13832377014660227425,iU 9897450749005147222,iU 8817285262794231202,iU 11919089773744121040,iU 1111810239747428149]
private lemma llT:combine 1 (iU 1) (iU 12412441098559120999) frD aHo=frE ++ List.replicate 1 0:=by decide+kernel
private def dit:List BF64:=[iU 11579477031882040919,iU 17360612124067773409,iU 3797436788002331968,iU 13487322730764239111,iU 7055588858752974632,iU 9070047192346661771,iU 17526184174358562435,iU 11840774068290235230,iU 12961414941658779264]
private lemma lk6:combine 0 (iU 1) (iU 1111810239747428149) frE aHo=dit ++ List.replicate 1 0:=by decide+kernel
private def frJ:List BF64:=[iU 14902943033509586186,iU 13797141072923418356,iU 4944842786214453160,iU 2007571657942919189,iU 13558017685939116038,iU 11758972932360618947,iU 11284361489917888672,iU 3908569931081327986,iU 7766647661374004176]
private lemma lk7:combine 1 (iU 17811767336050898589) (iU 1) aHo dit=frJ ++ List.replicate 1 0:=by decide+kernel
private def diu:List BF64:=[iU 10653401315805079864,iU 17456263073716726999,iU 15838640618491087408,iU 692652909312153618,iU 1979597791382204002,iU 11037417051152128585,iU 10552502876277498381,iU 11409570852173069963]
private lemma lk8:combine 0 (iU 12961414941658779264) (iU 7766647661374004176) frJ dit=diu ++ List.replicate 1 0:=by decide+kernel
private def frK:List BF64:=[iU 9926005949493934419,iU 18090284580025002531,iU 466497180568729894,iU 14340569901356207211,iU 10755566916232857102,iU 4384081159749788811,iU 3462783209426229395,iU 16548571530320616105]
private lemma lk9:combine 1 (iU 14778771677170118772) (iU 12961414941658779264) dit diu=frK ++ List.replicate 1 0:=by decide+kernel
private def diw:List BF64:=[iU 11197720745953492859,iU 2235277437319214854,iU 6152668505707452235,iU 290874265094782238,iU 15271731085557254782,iU 16209667634290487131,iU 11000268974075111052]
private lemma lla:combine 0 (iU 11409570852173069963) (iU 16548571530320616105) frK diu=diw ++ List.replicate 1 0:=by decide+kernel
private def frL:List BF64:=[iU 1218505136521308399,iU 10484223484821529908,iU 7038505555832668223,iU 18281194298149350427,iU 17082541683468548578,iU 14577270053302096649,iU 9789378885795694530]
private lemma ll1:combine 1 (iU 11279194427220422097) (iU 11409570852173069963) diu diw=frL ++ List.replicate 1 0:=by decide+kernel
private def dix:List BF64:=[iU 9648753053925498673,iU 6560081467284649759,iU 11638172211914379532,iU 18357219537349130137,iU 17125401210568660849,iU 17988623407375778777]
private lemma ll2:combine 0 (iU 11000268974075111052) (iU 9789378885795694530) frL diw=dix ++ List.replicate 1 0:=by decide+kernel
private def frM:List BF64:=[iU 2863179423434439215,iU 9724984166955498838,iU 12479630699809232925,iU 2668732703780546686,iU 4275617587294419153,iU 3900528810415749755]
private lemma ll3:combine 1 (iU 1574564357611256348) (iU 11000268974075111052) diw dix=frM ++ List.replicate 1 0:=by decide+kernel
private def dio:List BF64:=[iU 9108607607494433800,iU 474442185236120812,iU 12333471540327899469,iU 4739889345649281520,iU 2894309947108183271]
private lemma llU:combine 0 (iU 17988623407375778777) (iU 3900528810415749755) frM dix=dio ++ List.replicate 1 0:=by decide+kernel
private def frF:List BF64:=[iU 14774922568411780327,iU 11908034960259720339,iU 5658127925660448160,iU 13030502387401586416,iU 3039074390627488984]
private lemma llV:combine 1 (iU 4505141897472348946) (iU 17988623407375778777) dix dio=frF ++ List.replicate 1 0:=by decide+kernel
private def dip:List BF64:=[iU 18149698032873847905,iU 17211414058697298123,iU 4144920916635827874,iU 2099366104733923130]
private lemma llW:combine 0 (iU 2894309947108183271) (iU 3039074390627488984) frF dio=dip ++ List.replicate 1 0:=by decide+kernel
private def frG:List BF64:=[iU 15676750667439580677,iU 12976673097829699270,iU 3677181656200922041,iU 4158727106741047420]
private lemma llX:combine 1 (iU 594308217286731935) (iU 2894309947108183271) dio dip=frG ++ List.replicate 1 0:=by decide+kernel
private def diq:List BF64:=[iU 7828194763663490404,iU 15800407742037503785,iU 1113633499674186179]
private lemma lk1:combine 0 (iU 2099366104733923130) (iU 4158727106741047420) frG dip=diq ++ List.replicate 1 0:=by decide+kernel
private def frH:List BF64:=[iU 10731328771540574292,iU 1352771873953751502,iU 14052102283484052147]
private lemma lk2:combine 1 (iU 5121374416809304501) (iU 2099366104733923130) dip diq=frH ++ List.replicate 1 0:=by decide+kernel
private def eeT:List BF64:=[iU 4850549991168089363,iU 3596471797603527668]
private lemma lk3:combine 0 (iU 1113633499674186179) (iU 14052102283484052147) frH diq=eeT ++ List.replicate 1 0:=by decide+kernel
private def frI:List BF64:=[iU 3317653127565298790,iU 12037782153829849111]
private lemma lk4:combine 1 (iU 3966628451040187303) (iU 1113633499674186179) diq eeT=frI ++ List.replicate 1 0:=by decide+kernel
private def hK6:List BF64:=[iU 2627299341764893037]
private lemma lk5:combine 0 (iU 3596471797603527668) (iU 12037782153829849111) frI eeT=hK6 ++ List.replicate 1 0:=by decide+kernel
lemma lXQ{E:Type*} [Field E] [CharP E 2](ι:BF64 →+* E)
  (x:E)(v:leval ι aLX x=0)(d:leval ι aHo x=0):x=0:=by
 have p:=ag6 ι 2 1 (iU 1) (iU 92055202510182831) frD llS v d
 have q:=ag6 ι 1 1 (iU 1) (iU 12412441098559120999) frE llT p d
 have e:=ag6 ι 0 1 (iU 1) (iU 1111810239747428149) dit lk6 q d
 have r:=ag6 ι 1 1 (iU 17811767336050898589) (iU 1) frJ lk7 d e
 have f:=ag6 ι 0 1 (iU 12961414941658779264) (iU 7766647661374004176) diu lk8 r e
 have s:=ag6 ι 1 1 (iU 14778771677170118772) (iU 12961414941658779264) frK lk9 e f
 have g:=ag6 ι 0 1 (iU 11409570852173069963) (iU 16548571530320616105) diw lla s f
 have t:=ag6 ι 1 1 (iU 11279194427220422097) (iU 11409570852173069963) frL ll1 f g
 have h:=ag6 ι 0 1 (iU 11000268974075111052) (iU 9789378885795694530) dix ll2 t g
 have u:=ag6 ι 1 1 (iU 1574564357611256348) (iU 11000268974075111052) frM ll3 g h
 have a:=ag6 ι 0 1 (iU 17988623407375778777) (iU 3900528810415749755) dio llU u h
 have l:=ag6 ι 1 1 (iU 4505141897472348946) (iU 17988623407375778777) frF llV h a
 have b:=ag6 ι 0 1 (iU 2894309947108183271) (iU 3039074390627488984) dip llW l a
 have m:=ag6 ι 1 1 (iU 594308217286731935) (iU 2894309947108183271) frG llX a b
 have c:=ag6 ι 0 1 (iU 2099366104733923130) (iU 4158727106741047420) diq lk1 m b
 have n:=ag6 ι 1 1 (iU 5121374416809304501) (iU 2099366104733923130) frH lk2 b c
 have j:=ag6 ι 0 1 (iU 1113633499674186179) (iU 14052102283484052147) eeT lk3 n c
 have o:=ag6 ι 1 1 (iU 3966628451040187303) (iU 1113633499674186179) frI lk4 c j
 have k:=ag6 ι 0 1 (iU 3596471797603527668) (iU 12037782153829849111) hK6 lk5 o j
 have w:ι (iU 2627299341764893037)≠0:=(_root_.map_ne_zero ι).mpr (by decide+kernel)
 change ι (iU 2627299341764893037)*x+0=0 at k
 exact(mul_eq_zero.mp (by simpa using k:ι (iU 2627299341764893037)*x=0)).resolve_left w
end
end ProximityPrize.SubmissionBinaryLower.Fq
end
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
lemma cMF{D:kA}(S:pX D)
  (e:D.gj 1=0)(cap:∀ i,D.k i<=3)
  (R T:E)
  (n:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (i:I):
  let A:=((D.gj 2).map ι).rootMultiplicity (ufu i)
  let f:=(D.ResY.map ι).rootMultiplicity (ufu i)
  let w:=((D.gj 2*D.gj 0).derivative.map ι).rootMultiplicity (ufu i)
  (A+11+u1M D i<=f+(if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0)) /\
  (D.k i=1->f=A+4 -> ∀ m,2*A+10+m=5*w+8->cph A m):=by
 dsimp only
 have a:∀ p:K[X],p≠0->p.map ι≠0:=
  fun p O=>(Polynomial.map_ne_zero_iff ι.injective).mpr O
 have B:=u1L S e R T n (D.y i) (ufu i)
 dsimp only at B
 have M:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[M,mul_one] at B
 obtain⟨hmod,hm_ge,h1,aXr⟩:=B
 have b:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have J:(X-C (ufu i))^(2*D.k i)∣((D.ahV (D.y i) 0).comp (X^2)).map ι:=by
  rw[b]
  simpa only[Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have H:(X-C (ufu i))^(2*(D.k i-2))∣((D.ahV (D.y i) 2).comp (X^2)).map ι:=
  u8D (D.upQ i 2).1
 have c:=cLR S e (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) J H
 have j:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have o:=u2U D e i
  have v:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[v] at o
  have x:=_root_.map_dvd (Polynomial.mapRingHom ι) o
  rw[b]
  simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using x
 have r:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  a _ (uoi S e (D.y i)).2.2.2.1
 have h:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff r).mpr j
 have G:=cap i
 let t (i:I):=D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 have l:D.k i=0\/D.k i=1\/D.k i=2\/D.k i=3:=by omega
 rcases l with d | d | d | d
 ·simp[u1M,d]
  have s:=hEF _ _ _ hm_ge
  rw[d] at c
  omega
 ·simp[u1M,d]
  rw[d] at c h
  have s:=hEG _ _ _ (by omega) hm_ge hmod h1
  refine⟨by omega,?_⟩
  intro N m x
  exact mfi _ _ _ _ _ hmod hm_ge h1 aXr (by omega) (by omega) N (by simpa using x)
 ·simp[u1M,d]
  rw[d] at c h
  by_cases u:t i
  ·rw[ite_eq_left u.2]
   have q:((D.gj 2).map ι).IsRoot (ufu i):=by
    rw[IsRoot,b,eval_map_apply,fw0 D e i u.2,map_zero]
   have g:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
    (rootMultiplicity_pos (a _ D.GV)).mpr q
   have s:=hEI _ _ _ g (by omega) hm_ge hmod
   omega
  ·rw[ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 from fun z=>u ⟨d,z⟩)]
   have s:=hEH _ _ _ (by omega) hm_ge hmod
   omega
 ·simp[u1M,d]
  rw[d] at c h
  have q:((D.gj 2).map ι).IsRoot (ufu i):=by
   rw[IsRoot,b,eval_map_apply,hUL D e i d,map_zero]
  have g:1<=((D.gj 2).map ι).rootMultiplicity (ufu i):=
   (rootMultiplicity_pos (a _ D.GV)).mpr q
  have s:=hEJ _ _ _ g (by omega) hm_ge hmod
  omega
end
section
lemma u5y{x:L}(a:∀ i,ufu i≠x)(D:kA)(k:ℕ):
  x ∉ ufV D k:=by
 intro b
 obtain⟨i,_,e⟩:=Finset.mem_map.mp b
 exact a i e
lemma uxS(D:kA)(k:ℕ)(i:I):
  (uhp (ufV D k)).rootMultiplicity (ufu i)=if D.k i=k then 1 else 0:=by
 simp only[uqa,utL]
noncomputable abbrev uof (D:kA):=(D.gj 2).map ι*(jF.map ι)^11
noncomputable abbrev uog (D:kA):=(D.ResY.map ι) *
 (uhp (ufV D 0))^12*(uhp (ufV D 1))^7
lemma biA(D:kA):(D.gj 2).map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.GV
lemma aPg:jF.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr cbr
lemma cfh(D:kA):D.ResY.map ι≠0:=
 (Polynomial.map_ne_zero_iff ι.injective).mpr D.aQX
lemma dIf(D:kA):uof D≠0:=
 mul_ne_zero (biA D) (pow_ne_zero _ aPg)
lemma eDy(D:kA):uog D≠0:=
 mul_ne_zero (mul_ne_zero (cfh D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _))
lemma hUG(D:kA)(x:L):
  (uof D).rootMultiplicity x=((D.gj 2).map ι).rootMultiplicity x +
   11*(jF.map ι).rootMultiplicity x:=by
 unfold uof
 rw[rootMultiplicity_mul (dIf D),uiK _ aPg]
lemma hUJ(D:kA)(x:L):
  (uog D).rootMultiplicity x=(D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0):=by
 unfold uog
 rw[rootMultiplicity_mul (eDy D),rootMultiplicity_mul (mul_ne_zero (cfh D)
  (pow_ne_zero _ (ulM _))),uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa]
 split_ifs<;>omega
lemma hUE{D:kA}(S:pX D)
  (b:D.gj 1=0)(cap:∀ i,D.k i<=3)
  (R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  : ∃ H:L[X],H≠0/\uog D=uof D*H:=by
 have c:uof D∣uog D:=by
  apply ehN (dIf D) (eDy D)
  intro x
  rw[hUG,hUJ]
  by_cases h:∃ i,ufu i=x
  ·obtain⟨i,rfl⟩:=h
   rw[show (jF.map ι).rootMultiplicity (ufu i)=1 from uup i,
    mul_one]
   simp only[utL]
   have h:=(cMF S b cap R T a i).1
   omega
  ·push Not at h
   rw[u5P x h,ite_eq_right (u5y h D 0),
    ite_eq_right (u5y h D 1),mul_zero,add_zero,add_zero,add_zero]
   exact(hUI S b R T a x h).1
 obtain⟨H,eq⟩:=c
 exact⟨H,fun d=>eDy D (by rw[eq,d,mul_zero]),eq⟩
lemma u5z(D:kA){H:L[X]}(e:H≠0)
  (d:uog D=uof D*H):
  H.natDegree+2097176<=8*(D.W_F-5242874)+12*D.n0+7*D.n1:=by
 have c:=congrArg natDegree d
 unfold uog uof at c
 rw[natDegree_mul (mul_ne_zero (cfh D) (pow_ne_zero _ (ulM _))) (pow_ne_zero _ (ulM _)),
  natDegree_mul (cfh D) (pow_ne_zero _ (ulM _)),
  natDegree_mul (dIf D) e,natDegree_mul (biA D) (pow_ne_zero _ aPg),
  natDegree_pow,natDegree_pow,natDegree_pow,boz,urI,urI,u3S,utz,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at c
 have a:=D.di5
 have b:=D.hWF_lo
 change 5*1048575<=D.W_F+1 at b
 change D.ResY.natDegree<=8*D.W_F-20*1048575+4+(D.gj 2).natDegree at a
 omega
lemma fwV(D:kA){H:L[X]}(b:H≠0)
  (a:uog D=uof D*H)(x:L):
  (D.ResY.map ι).rootMultiplicity x +
   (if x∈ufV D 0 then 12 else 0)+(if x∈ufV D 1 then 7 else 0)=
  ((D.gj 2).map ι).rootMultiplicity x+11*(jF.map ι).rootMultiplicity x +
   H.rootMultiplicity x:=by
 rw[<-hUJ,<-hUG,a,rootMultiplicity_mul (mul_ne_zero (dIf D) b)]
lemma cME(D:kA){H:L[X]}(b:H≠0)
  (a:uog D=uof D*H)(i:I):
  (D.ResY.map ι).rootMultiplicity (ufu i) +
   (if D.k i=0 then 12 else 0)+(if D.k i=1 then 7 else 0)=
  ((D.gj 2).map ι).rootMultiplicity (ufu i)+11+H.rootMultiplicity (ufu i):=by
 have h:=fwV D b a (ufu i)
 simpa only[utL,show (jF.map ι).rootMultiplicity (ufu i)=1 from
   uup i,mul_one] using h
noncomputable abbrev aJC (D:kA)(H:L[X]):=
 (jF.map ι*(H*uhp (ufV D 1))).derivative
noncomputable abbrev bgO (D:kA):=
 (D.gj 2*D.gj 0).derivative.map ι
lemma uzj{D:kA}(S:pX D)
  (c:D.gj 1=0){H:L[X]}(a:uog D=uof D*H):
  (aJC D H≠0)/\(∀ x:L,
   2*((D.gj 2).map ι).rootMultiplicity x+10*(jF.map ι).rootMultiplicity x +
   (aJC D H).rootMultiplicity x=
   5*(bgO D).rootMultiplicity x+(if x∈ufV D 0 then 12 else 0) +
    (if x∈ufV D 1 then 8 else 0)):=by
 obtain⟨_,hg,wn,_,_,fr⟩:=uoi S c 0
 let V:=(D.gj 2*(D.ahV 0 0).comp (X^2) +
  (D.gj 0+D.gj 2*C ((0:K)^4))*(D.ahV 0 2).comp (X^2))
 have g:((D.gj 2).map ι*(D.gj 0+D.gj 2*C ((0:K)^4)).map ι).derivative=bgO D:=by
  rw[<-Polynomial.map_mul,derivative_map,hg]
 have b:D.ResY.map ι=
   (D.gj 2).map ι*(V.map ι)^4+(D.gj 0+D.gj 2*C ((0:K)^4)).map ι*(bgO D)^4:=by
  rw[fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow]
 have w:bgO D≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr wn
 have e:=u9K _ _ (jF.map ι) _ _ _ (uhp (ufV D 0))
  (uhp (ufV D 1)) H b g a
 have n:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
  (pow_ne_zero 12 (ulM (ufV D 0)))) (pow_ne_zero 8 (ulM (ufV D 1)))
 have h:aJC D H≠0:=by
  intro z
  apply n
  unfold aJC at z
  rw[<-e,z,mul_zero]
 refine⟨h,?_⟩
 intro x
 have f:=congrArg (fun p:L[X]=>p.rootMultiplicity x) e
 have d:=mul_ne_zero (pow_ne_zero 2 (biA D)) (pow_ne_zero 10 aPg)
 rw[rootMultiplicity_mul (mul_ne_zero d h),rootMultiplicity_mul d,
  uiK _ (biA D),uiK _ aPg,
  rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (ulM _))),
  uiK _ w,uiK _ (ulM _),
  uiK _ (ulM _),uqa,uqa] at f
 unfold aJC
 split_ifs at f ⊢<;>omega
end
section
lemma dOc(D:kA):((D.gj 2).map ι).natDegree<=D.W_F-5242874:=by
 rw[natDegree_map_eq_of_injective ι.injective]
 have h:=D.uh3 2
 have b:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
 rw[b] at h
 have a:D.W_F+1-5242875=D.W_F-5242874:=Nat.succ_sub_succ D.W_F 5242874
 exact a ▸ h
lemma hUF{D:kA}(S:pX D)
  (b:D.gj 1=0)(cap:∀ i,D.k i<=3)
  (R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(f:H≠0)(c:uog D=uof D*H)
  (x:L)(h:x∈ufV D 1)(j:H.rootMultiplicity x=0):
  cph (((D.gj 2).map ι).rootMultiplicity x) ((aJC D H).rootMultiplicity x):=by
 obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp h
 have d:=(Finset.mem_filter.mp hi).2
 have r:=cME D f c i
 have g:=(uzj S b c).2 (ufu i)
 have e:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 simp only[utL,d,one_ne_zero,↓reduceIte,e,mul_one,add_zero] at r g
 exact(cMF S b cap R T a i).2 d (by omega) _ g
lemma mfk{D:kA}(S:pX D)
  (c:D.gj 1=0)
  (R T:E)
  (b:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(h:H≠0)(d:uog D=uof D*H)
  (x:L)(j:x ∉ ufV D 1)(f:H.rootMultiplicity x=0):
  cMG (((D.gj 2).map ι).rootMultiplicity x) ((aJC D H).rootMultiplicity x):=by
 by_cases a:∃ i,ufu i=x
 ·obtain⟨i,rfl⟩:=a
  have l:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
  have e:=mul_ne_zero h (ulM (ufV D 1))
  have n:=mul_ne_zero aPg e
  have k:=fvx _ (ufu i) n
   (by rw[rootMultiplicity_mul n,rootMultiplicity_mul e,uqa,ite_eq_right j,l,f])
  exact Or.inl (k.le.trans (Nat.zero_le _))
 ·push Not at a
  have m:=u5y a D 0
  have g:=(uzj S c d).2 x
  have r:=fwV D h d x
  simp only[u5P x a,m,j,f,↓reduceIte,mul_zero,add_zero] at g r
  exact(hUI S c R T b x a).2 r.symm _ g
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
open Polynomial Fq DE ufC
open scoped BigOperators Classical
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]
section
omit [CharP F 2] in
lemma mgS{p:F[X]}(k:ℕ)(d:0< k)
  (b:p∣hasseDeriv k p):hasseDeriv k p=0:=by
 by_contra a
 have e:=Polynomial.natDegree_hasseDeriv_le p k
 have c:=natDegree_le_of_dvd b a
 exact a (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
omit [CharP F 2] in
lemma bO0(p:F[X])(a:p≠0)(x:F)(k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ a) a),ih,Nat.succ_mul]
omit [CharP F 2] in
lemma mle[IsAlgClosed F]{p:F[X]}(b:p.natDegree≠0):
  ∃ x:F,p.IsRoot x:=by
 apply IsAlgClosed.exists_root
 intro a
 apply b
 simp[natDegree,a]
end
section
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
end
section
omit [CharP F 2] in
lemma extract[IsAlgClosed F](p:F[X])(k:ℕ)(f:0< k)
  (a:p≠0)(h:∀ x:F,k∣p.rootMultiplicity x):∃ q:F[X],p=q^k:=by
 by_cases g:p.natDegree=0
 ·obtain⟨z,hz⟩:=natDegree_eq_zero.mp g
  obtain⟨v,hv⟩:=IsAlgClosed.exists_pow_nat_eq z f
  exact⟨C v,by rw[<-map_pow,hv,hz]⟩
 obtain⟨x,hx⟩:=mle g
 have b:=(rootMultiplicity_pos a).mpr hx
 have j:k<=p.rootMultiplicity x:=Nat.le_of_dvd b (h x)
 obtain⟨r,hr⟩:=(le_rootMultiplicity_iff a).mp j
 have c:r≠0:=by intro z;apply a;rw[hr,z,mul_zero]
 have d:(Polynomial.X-C x)≠0:=X_sub_C_ne_zero _
 have l:r.natDegree< p.natDegree:=by
  rw[hr,natDegree_mul (pow_ne_zero _ d) c,natDegree_pow,natDegree_X_sub_C]
  omega
 have m (y:F):k∣r.rootMultiplicity y:=by
  have e:=h y
  rw[hr,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ d) c),bO0 _ d] at e
  exact(Nat.dvd_add_right (dvd_mul_right _ _)).mp e
 obtain⟨s,hs⟩:=extract r k f c m
 exact⟨(Polynomial.X-C x)*s,by rw[mul_pow,<-hs,hr]⟩
termination_by p.natDegree
omit [CharP F 2] in
lemma mjV(a b:F[X])(c:a≠0):
  ∃ (g u v:F[X]),g≠0/\u≠0/\IsCoprime u v/\a=g*u/\b=g*v:=by
 let g:=gcd b a
 let u:=a/g
 let v:=b/g
 have f:g≠0:=ne_zero_of_dvd_ne_zero c (gcd_dvd_right _ _)
 have d:a=g*u:=(EuclideanDomain.mul_div_cancel' f (gcd_dvd_right b a)).symm
 have h:b=g*v:=(EuclideanDomain.mul_div_cancel' f (gcd_dvd_left b a)).symm
 have e:=(mul_ne_zero_iff.mp (show g*u≠0 by rwa [<-d]))
 exact⟨g,u,v,e.1,e.2,(isCoprime_div_gcd_div_gcd c).symm,d,h⟩
def fPF(a b:F[X]):Prop:=
 ∃ (g d w:F[X]),g≠0/\d≠0/\IsCoprime d w/\a=g*d^128/\b=g*w^128
omit [CharP F 2] in
lemma fPF.orders{a b:F[X]}(h:fPF a b)(e:b≠0)(x:F):
  a.rootMultiplicity x % 128=b.rootMultiplicity x % 128:=by
 obtain⟨g,d,w,gn,dn,_,ha,hb⟩:=h
 have c:w≠0:=by intro z;apply e;rw[hb,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
 rw[ha,hb,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),
  rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ c)),bO0 _ dn,bO0 _ c]
 omega
end
section
lemma l9B[IsAlgClosed F](u v:F[X])(d:u≠0)(g:v≠0)
  (a:IsCoprime u v)(b:v*u.derivative+u*v.derivative=0):
  ∃ r s:F[X],u=r^2/\v=s^2:=by
 have e:u.derivative=0:=by
  rw[<-hasseDeriv_one]
  apply mgS _ (by decide)
  apply a.dvd_of_dvd_mul_left
  refine⟨-v.derivative,?_⟩
  rw[hasseDeriv_one]
  linear_combination b
 have h:v.derivative=0:=by
  rw[e,mul_zero,zero_add] at b
  exact(mul_eq_zero.mp b).resolve_left d
 have c (p:F[X])(pn:p≠0)(dp:p.derivative=0):∃ q,p=q^2:=by
  apply extract p _ (by decide) pn
  intro x
  refine ekR x p 1 pn (by simp) 1 ?_
  intro i j
  have f:i=0:=by omega
  rw[f,pow_zero,Ny,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
 obtain⟨r,hr⟩:=c u d e
 obtain⟨s,hs⟩:=c v g h
 exact⟨r,s,hr,hs⟩
lemma iHa[IsAlgClosed F](J D:F[X])(h:J≠0)(e:D≠0)
  (k:ℕ)(d:∀ i,i<k->Ny (2^i) J D=0):
  ∃ g u v:F[X],g≠0/\u≠0/\v≠0/\IsCoprime u v /\
    J=g*u^(2^k)/\D=g*v^(2^k):=by
 induction k with
 | zero=>
  obtain⟨g,u,v,gn,un,XA,hj,hd⟩:=mjV J D h
  have c:v≠0:=by intro n;apply e;rw[hd,n,mul_zero]
  exact⟨g,u,v,gn,un,c,XA,by simpa using hj,by simpa using hd⟩
 | succ k ih=>
  obtain⟨g,u,v,gn,un,c,XA,hj,hd⟩:=ih (fun i m=>d i (by omega))
  have b:=d k (by omega)
  rw[Ny,hj,hd,mul_comm g (u^_),mul_comm g (v^_),u2a u g k _ le_rfl,
   u2a v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at b
  have a:(v*u.derivative+u*v.derivative)^(2^k)=0:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination b -
    u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  have f:=eq_zero_of_pow_eq_zero a
  obtain⟨r,s,hr,hs⟩:=l9B u v un c XA f
  have j:r≠0:=by intro z;apply un;rw[hr,z,_root_.sq,zero_mul]
  have l:s≠0:=by intro z;apply c;rw[hs,z,_root_.sq,zero_mul]
  rw[hr,hs] at XA
  refine⟨g,r,s,gn,j,l,(IsCoprime.pow_iff (by decide) (by decide)).mp XA,?_,?_⟩
  ·rw[hj,hr,<-pow_mul,pow_succ']
  ·rw[hd,hs,<-pow_mul,pow_succ']
end
section
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
structure acd (S:Source F)(a b c Zp W:F[X]):Prop where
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
 large:15104<=S.U.natDegree
variable {a b c Zp W:F[X]}
end
section
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
end
section
variable {F:Type} [Field F] [CharP F 2]
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def agz(S:Source F)(R:Finset F):Prop:=
 ∀ x∈R,S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0
omit [CharP F 2] in
lemma bms(r:F[X])(R:Finset F)
  (a:r.natDegree<R.card)(z: ∀ x∈R,r.eval x=0):r=0:=by
 by_contra e
 have b:R⊆r.roots.toFinset:=by
  intro x d
  exact Multiset.mem_toFinset.mpr ((mem_roots e).mpr (z x d))
 have c:=(Finset.card_le_card b).trans
  ((Multiset.toFinset_card_le _).trans (card_roots' r))
 omega
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
lemma aju{M:ℕ}(a:Pb S M){R:Finset F}(c:agz S R):R.card<=M:=by
 obtain⟨r,rp,q,qn,qd,eq⟩:=a
 have b (x:F)(hx:x∈R):r<=q.rootMultiplicity x:=by
  obtain⟨j,u,e⟩:=c x hx
  apply(le_rootMultiplicity_iff qn).mpr
  have d:=a5o.mul S r q eq (RingHom.id F) x
   (by simpa using j) (by simpa using u) (by simpa using e)
  simpa using d
 have a:=(Finset.sum_le_sum b).trans (uj9 q R)
 rw[Finset.sum_const,smul_eq_mul] at a
 exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a.trans_lt qd))
end
section
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
