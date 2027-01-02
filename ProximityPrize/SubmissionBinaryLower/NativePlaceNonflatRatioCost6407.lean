import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
section UnitCrossCubic67
namespace ProximityPrize.SubmissionBinaryLower.bNe
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma mGB:oN 1048575 2796 12655 2797 = ![3913003,7293837592,0,7648132106112604,16040045059544658739,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2796 12655 12655 = ![31480900,220269628330,0,230969183346181690,1975405822220432430565,0,0,0]:=by
 apply Iq 1048575 2796 12655 2797 4929 0 2796 0 2797 0 0 (by decide) _ _ mGB
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2796 12655 12656 = ![31483696,220305011710,0,231006285469957780,1975875349596818849515,0,0,0]:=by
 rw[show (12656:ℕ)=12655+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2796 12655 15452 = ![35392504,273415939944,3644962994,286697069756905752,2734353978001535678656,53711753253390243481,51223575706480,5096569017410]:=by
 apply Iq 1048575 2796 12655 12656 1398 1 2796 2 2794 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqp:oN 1048575 2795 12651 2796 = ![3910206,7286017180,0,7639931821509910,16017117063795526315,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2795 12651 12652 = ![31462654,220087351772,0,230778052743657110,1973297275591264883435,0,0,0]:=by
 apply Iq 1048575 2795 12651 2796 4928 0 2795 0 2796 0 0 (by decide) _ _ lqp
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2795 12651 15446 = ![35368666,273143363770,3641054186,286411253246257600,2730749868030442607370,53636972880778924945,51152259507316,5089283000230]:=by
 apply Iq 1048575 2795 12651 12652 1397 1 2794 2 2794 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2795 12651 15447 = ![35368666,273143363770,3641054186,286411253246257600,2730749868030442607370,53636972880778924945,51152259507316,5089283000230]:=by
 rw[show (15447:ℕ)=15446+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,751,11178419347,147,164,427682,7721633804,(if q=1 then 18897955999 else 33936192644),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4223 23839 25675463653 241048528 q (768680819*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.bNe
namespace ProximityPrize.SubmissionBinaryLower.bNe
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def aEM:sN.qZ:=
 ⟨4223,2796,1213,1331,1,12655,23839,25678458403,241055277,768563387,768680819,5936200000000000000,true,146845202612,3,
  ⟨true,749,10811922325,152,165,427681,7702444214,18512269387,0,0⟩,⟨true,749,10811922325,152,165,427681,7702444214,33174414221,0,0⟩,
  35392504,273415939944,3644962994,286697069756905752,2734353978001535678656,53711753253390243481,51223575706480,5096569017410,
  35368666,273143363770,3641054186,286411253246257600,2730749868030442607370,53636972880778924945,51152259507316,5089283000230,
  37014041420,142967515597717,37004103566,142913656800133,36984400183,142813968124677,37033756046,143067287173459,36984400183,142813968124677,65039174012,302041807958951,64967945185,301600748685665,68204656821,321970966362449,68104007686,321335968271045⟩
def OO(n₀ n₁ n₃ E:ℤ):ℤ:=(17505710839:ℤ)+-2400*(n₀+n₁)+(414)*n₃+-2398*E
abbrev KX:=aEM.KX
abbrev MC:=aEM.MC
private lemma adI:sN.Cert aEM:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
lemma bJV:aEM.agN 16201532325 2796 16196289450 2795 17557542517 (-2426) 236 (-2424)=true:=by decide+kernel
lemma cwa:aEM.DN 1 5 0 (-7739412306282799805830) 27182788449793308 60564241331761066 30277843319062600 (-30099361757033950) 2206076031524 (-3004113608593270)=true:=by decide+kernel
lemma cwb:aEM.DN 1 42 0 (-7740170710225318371788) 27182787141152666 60564589538448564 30278192983800440 (-30097831341862328) 2555159826592 (-3004248327598152)=true:=by decide+kernel
lemma cwc:aEM.DN 1 42 37 (-7740649426390206138070) 27182652422147784 60564940400872260 30278543846224136 (-30097865473573784) 2905732998496 (-3003978744962492)=true:=by decide+kernel
lemma ugzRm20:aEM.DN 2 10 0 (-15478824602495952688018) 54365576864217950 121128482584719782 60555686598729616 (-60198723474904444) 4412152060228 (-6008227213277732)=true:=by decide+kernel
lemma cwf:aEM.DN 2 84 0 (-15480341410380989819934) 54365574246936666 121129178998094778 60556385928205296 (-60195662644561200) 5110319650364 (-6008496651287496)=true:=by decide+kernel
lemma cwg:aEM.DN 2 84 74 (-15481298842710765352498) 54365304808926902 121129880722942170 60557087653052688 (-60195730907984112) 5811465994172 (-6007957486016176)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(k:tau<=t)
  (d:2388*(n₀+n₁)+2796*tau<=620156320)
  (g:284860*1000000<=1000000*t+2221727*n₀+1110712*n₁-1106960*n₃-110208*tau+94*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl bJV;linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
 ·apply sN.agm bJV;linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
 · rcases n with rfl | rfl
   ·rw[sN.CI cwa];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
   ·rw[sN.CI ugzRm20];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
 · rcases n with rfl | rfl
   ·rw[sN.CI cwb];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
   ·rw[sN.CI cwf];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
 · rcases n with rfl | rfl
   ·rw[sN.CI cwc];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
   ·rw[sN.CI cwg];linarith only[g,e,f,l,j,m,h,k,c,a,d,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.bNe
end UnitCrossCubic67
section UnitNativePlaceNonflatRatioCost6407
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY lY.kA Fl
open Hv ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
local notation "I" => BinaryIRSProfile.Index
lemma l5d{D:kA}(q d e:K[X])(m:ℕ)
  (M:d≠0)(v:e≠0)(f:IsCoprime d e)
  (n:Hj (St D)≠0)
  (s:ji q=(Hj (St D)/(ji e)^m)*(ji d)^m):
  let b:=Hj (St D)/(ji e)^m
  ∃ P:K[X],P≠0/\b=ji P/ji jF /\
   (∀ i:I,2<=D.k i->P.eval (BinaryIRSProfile.domain i)=0) /\
   -((D.n0+D.n1:ℕ):ℤ)<=jO b:=by
 dsimp only
 let b:=Hj (St D)/(ji e)^m
 let L:=D.gj 2*D.gj 1
 have o:=UZ
 have H:jF≠0:=fun z=>by rw[z,natDegree_zero] at o;omega
 have G (p:K[X])(pn:p≠0):ji p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have w:=G _ H
 have F:=G _ v
 obtain⟨O,On,Oder,Oform⟩:=hPh L jF H
  (Hj (St D)) n rfl
 have a:=s
 change ji q=b*(ji d)^m at a
 have c:b=ji O/(ji jF*(ji e)^m):=by
  unfold b
  rw[Oform,div_div]
 have clear:O*d^m=q*jF*e^m:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[c] at a
  field_simp at a
  linear_combination -a
 have j:e^m∣O*d^m:=by
  rw[clear]
  exact dvd_mul_left _ _
 have B:IsCoprime (e^m) (d^m):=f.symm.pow_left.pow_right
 obtain⟨P,fac⟩:=B.dvd_of_dvd_mul_right j
 have A:P≠0:=fun z=>On (by rw[fac,z,mul_zero])
 have y:b=ji P/ji jF:=by
  rw[c,fac,map_mul,map_pow]
  field_simp
 have S:P*d^m=q*jF:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_mul,map_pow]
  rw[y] at a
  field_simp at a
  linear_combination -a
 have g (i:I)(hi:2<=D.k i):P.eval (BinaryIRSProfile.domain i)=0:=by
  let x:=BinaryIRSProfile.domain i
  have lx:L.eval x=0:=by unfold L;rw[eval_mul,upT i hi,mul_zero]
  have Q:jF.eval x=0:=ujw i
  have R:=congrArg (eval x) Oder
  rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,lx,Q,zero_mul,mul_zero,add_zero] at R
  have h:O.eval x=0:=sq_eq_zero_iff.mp R.symm
  by_cases N:e.eval x=0
  ·have T:d.eval x≠0:=by
    rintro W
    obtain⟨U,V,bez⟩:=f
    have q:=congrArg (eval x) bez
    rw[eval_add,eval_mul,eval_mul,eval_one,N,W,mul_zero,mul_zero,add_zero] at q
    exact zero_ne_one q
   have e:=congrArg (eval x) S
   rw[eval_mul,eval_mul,eval_pow,Q,mul_zero] at e
   exact(mul_eq_zero.mp e).resolve_right (pow_ne_zero m T)
  ·have e:=congrArg (eval x) fac
   rw[eval_mul,eval_pow,h] at e
   exact(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m N)
 let l:=ugY D
 have t (i:I)(hi:i∈l):(X-C (BinaryIRSProfile.domain i))^1∣P:=by
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (g i (Finset.mem_filter.mp hi).2)
 have r:=utE l BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  P A (fun _=>1) t
 have u:D.n2+D.n3<=P.natDegree:=by
  simpa only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one,l,uk0] using r
 refine⟨P,A,y,g,?_⟩
 change -((D.n0+D.n1:ℕ):ℤ)<=jO b
 rw[y,ufz (G _ A) w,spatialDegree_algebraMap,spatialDegree_algebraMap,o]
 have eq:=D.asJ
 change D.n0+D.n1+D.n2+D.n3=2097152 at eq
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY lY.kA Hv
open Fl VE ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5300
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
structure fz7 {D:kA}(S:pX D)(q:K[X]) where
 num:K[X]
 den:K[X]
 aF8:K[X]
 cVv:num≠0
 abU:den≠0
 auxiliary_ne:aF8≠0
 numerator_denominator_coprime:IsCoprime num den
 derivative_ne:(num*den).derivative≠0
 wronskian_form:ji q=(ji aF8/ji jF)*(ji num)^2
 auxiliary_high_roots: ∀ i:I,2<=D.k i->aF8.eval (BinaryIRSProfile.domain i)=0
 auxiliary_three: ∀ i:I,3<=D.k i->2<=aF8.rootMultiplicity (BinaryIRSProfile.domain i)
 auxiliary_degree:jO (ji aF8/ji jF)=
  jO (Hj (St D))-2*(den.natDegree:ℤ)
 derivative_degree:2*((num*den).derivative.natDegree:ℤ)+
  jO (Hj (St D))<=4*(den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)
 odd_degree:jO (Hj (St D))<=(D.W_F:ℤ)-5242874
 plane_excess:5*max 0 (jO (Ec S)-1048575)<=
  2*((D.W_F:ℤ)-5242874-jO (Hj (St D)))
lemma l5N{D:kA}(S:pX D)(p0:S.P0=0)
  (bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (q r:K[X])(qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (l:Hj (St D)≠0)
  (o:E)(V:o^2=ji q/Hj (St D))
  (wd:rationalDerivative o≠0):Nonempty (fz7 S q):=by
 let f:=St D
 let O:=Hj f
 let φ:=jO O
 let t:ℤ:=D.W_F-5242874
 let wi:ℤ:=D.n0+D.n1
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have nz (p:K[X])(pn:p≠0):ji p≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have H:=nz _ Mn
 have wc:a*b≠0:=mul_ne_zero D.GV bn
 have wj:f≠0:=div_ne_zero (nz _ wc) H
 have wf:=nz _ qn
 have g:=ue4.2.1
 let P:=ji (C (jF.coeff 1))
 have Q:=nz _ (C_ne_zero.mpr g)
 have s:jO P=0:=by unfold P;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have wl:(ji q)^2=P*f+ji jF*O^2:=by
  have eq:ji (a*b)=ji jF*f:=by
   unfold f St a b
   field_simp
  rw[<-map_pow,q2,<-ufU]
  change rationalDerivative (ji (a*b))=_
  rw[eq,TA,ufU,ue4.1]
  rfl
 have fw:jO f<=2*t-2:=by
  have la:=D.uh3 2
  have lb:=D.uh3 1
  have lo:=D.hWF_lo
  change a.natDegree<=D.W_F+1-5242875 at la
  change b.natDegree<=D.W_F+1-3145725 at lb
  change 5242875<=D.W_F+1 at lo
  have v:(a*b).natDegree=a.natDegree+b.natDegree:=natDegree_mul D.GV bn
  change jO (ji (a*b)/ji jF)<=_
  rw[ufz (nz _ wc) H,spatialDegree_algebraMap,spatialDegree_algebraMap,
   UZ,v]
  dsimp only[t];omega
 have wk: -wi<=φ:=by
  let w:=(ugY D).map BinaryIRSProfile.domain
  have hw (x:K)(hx:x∈w):(a*b).eval x=0:=by
   obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
   unfold b
   rw[eval_mul,upT i (Finset.mem_filter.mp hi).2,mul_zero]
  have hM (x:K)(hx:x∈w):jF.eval x=0:=by
   obtain⟨i,_,rfl⟩:=Finset.mem_map.mp hx
   exact ujw i
  have n:=fpN (a*b) jF Mn O l rfl w hw hM
  simp only[w,Finset.card_map,uk0,UZ] at n
  change (((D.n2+D.n3):ℕ):ℤ)<=(2097152:ℤ)+φ at n
  have T:=D.asJ
  change D.n0+D.n1+D.n2+D.n3=2097152 at T
  dsimp only[wi]
  omega
 have we:(q.natDegree:ℤ)=1048576+φ:=by
  have wr:jO (P*f)< jO (ji jF*O^2):=by
   rw[EU Q wj,s,zero_add,EU H (pow_ne_zero 2 l),
    spatialDegree_algebraMap,UZ,El l,Nat.cast_ofNat]
   change D.W_F+1-5242875+2*(D.n0+D.n1)<537681 at width
   have lo:=D.hWF_lo
   change 5242875<=D.W_F+1 at lo
   dsimp only[wi,t] at wk fw
   change jO f<2097152+2*φ
   omega
  have e:=(usV (mul_ne_zero Q wj) (mul_ne_zero H (pow_ne_zero 2 l)) wr).2
  rw[<-wl,El wf,spatialDegree_algebraMap,
   EU H (pow_ne_zero 2 l),El l,spatialDegree_algebraMap,UZ] at e
  change (2:ℤ)*(q.natDegree:ℤ)=2097152+2*φ at e
  omega
 obtain⟨d,e,en,XA,re⟩:=eep o
 have wp:d≠0:=by
  intro z
  have r:=V
  rw[re,z,map_zero,zero_div,zero_pow (by decide)] at r
  exact div_ne_zero wf l r.symm
 have wo:(d*e).derivative≠0:=fun h=>wd (re.symm ▸ (liY en).mpr h)
 let m:=O/(ji e)^2
 have wb:m≠0:=div_ne_zero l (pow_ne_zero 2 (nz _ en))
 have U:ji q=m*(ji d)^2:=by
  rw[re,div_pow] at V
  have h:=(div_eq_iff l).mp V.symm
  unfold m
  rw[h]
  ring
 obtain⟨A,An,Af,highRoots,_⟩:=l5d q d e 2 wp en XA l U
 let j:=jF*e^4+d^4
 have Yd:j.derivative=C (jF.coeff 1)*e^4:=by
  unfold j
  rw[derivative_add,derivative_mul,ufG,ufG,ue4.1,mul_zero,add_zero,add_zero]
 have Yn:j≠0:=fun z=>by
  rw[z,derivative_zero] at Yd
  exact mul_ne_zero (C_ne_zero.mpr g) (pow_ne_zero 4 en) Yd.symm
 have yf:P*f=m^2*ji j:=by
  have wq:m^2*(ji e)^4=O^2:=by
   unfold m
   field_simp[nz _ en]
  rw[U,mul_pow] at wl
  simp only[j,map_add,map_mul,map_pow]
  linear_combination -wl+ji jF*wq-
   CharTwo.two_eq_zero (R:=E)*ji jF*m^2*(ji e)^4
 have M:jO m=φ-2*(e.natDegree:ℤ):=by
  unfold m
  rw[ufz l (pow_ne_zero 2 (nz _ en)),El (nz _ en),spatialDegree_algebraMap]
  simp only[φ,O,f,Nat.cast_ofNat]
 have ye:=congrArg jO yf
 rw[EU Q wj,s,zero_add,EU (pow_ne_zero 2 wb) (nz _ Yn),
  El wb,M,spatialDegree_algebraMap,Nat.cast_ofNat] at ye
 have ws:4*e.natDegree+1<=j.natDegree:=by
  have d:j.derivative≠0:=by rw[Yd];exact mul_ne_zero (C_ne_zero.mpr g) (pow_ne_zero _ en)
  have ld:j.natDegree≠0:=fun z=>d (derivative_of_natDegree_zero z)
  have h:=natDegree_derivative_lt ld
  rw[Yd,natDegree_mul (C_ne_zero.mpr g) (pow_ne_zero _ en),natDegree_C,natDegree_pow,zero_add] at h
  omega
 have F:φ<=t:=by omega
 obtain⟨low,w,low0,fjm,hd,split⟩:=usP 2 (by decide)
 have wn:=edX 2 jF low w d e j ⟨low0,fjm⟩ en hd split rfl
 change (d*e).derivative.natDegree<=e.natDegree+j.natDegree/4 at wn
 have W:2*((d*e).derivative.natDegree:ℤ)+φ<=4*(e.natDegree:ℤ)+t:=by omega
 have N:5*max 0 (jO (Ec S)-1048575)<=2*(t-φ):=by
  by_cases z:Ec S=0
  ·simp[z,jO]
   omega
  have Rn:ji r≠0:=by
   have y:=cLO S p0 (ji q) (ji r) (ji jF) H
    (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
   rw[y]
   exact mul_ne_zero wf (pow_ne_zero 2 z)
  have e:=uy7 S 1 0
  rw[<-r2,map_pow] at e
  let u:=b*((D.Pj 0).comp (X^2))+c*((D.Pj 1).comp (X^2))
  change (ji r)^2*Ec S=ji u at e
  have wh:=congrArg jO e
  have y:=cLO S p0 (ji q) (ji r) (ji jF) H
   (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
  rw[EU (pow_ne_zero 2 Rn) z,El Rn,y,
   EU wf (pow_ne_zero 2 z),El z,spatialDegree_algebraMap,
   spatialDegree_algebraMap,we] at wh
  have pb:=D.ulA 1
  have pc:=D.ulA 0
  have lb:=D.uh3 1
  have lc:=D.uh3 0
  change 2*(D.Pj 1).natDegree<=D.W_F-2097150 at pb
  change 2*(D.Pj 0).natDegree<=D.W_F at pc
  change b.natDegree<=D.W_F+1-3145725 at lb
  change c.natDegree<=D.W_F+1-1048575 at lc
  have wm:(u.natDegree:ℤ)<=7340024+2*t:=by
   unfold u
   have le:=natDegree_add_le (b*(D.Pj 0).comp (X^2)) (c*(D.Pj 1).comp (X^2))
   have left:=natDegree_mul_le (p:=b) (q:=(D.Pj 0).comp (X^2))
   have right:=natDegree_mul_le (p:=c) (q:=(D.Pj 1).comp (X^2))
   rw[ujX] at left right
   have low:=D.hWF_lo
   change 5242875<=D.W_F+1 at low
   dsimp only[t]
   omega
  norm_num only[Nat.cast_ofNat] at wh
  omega
 have wg (i:I)(hi:3<=D.k i):2<=A.rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  have wt:3<=b.rootMultiplicity x:=by
   have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
   change 2*D.k i-3<=b.rootMultiplicity x at h
   omega
  have mx:jF.eval x=0:=ujw i
  have lo:0<jF.rootMultiplicity x:=(rootMultiplicity_pos Mn).mpr mx
  have yl:j.rootMultiplicity x<=1:=by
   by_cases hy:j.eval x=0
   ·have dx:d.eval x=0:=by
     simp only[j,eval_add,eval_mul,eval_pow,mx,zero_mul,zero_add] at hy
     exact eq_zero_of_pow_eq_zero hy
    have ex:e.eval x≠0:=by
     intro ex
     obtain⟨B,G,bez⟩:=XA
     have h:=congrArg (eval x) bez
     rw[eval_add,eval_mul,eval_mul,eval_one,dx,ex,mul_zero,mul_zero,add_zero] at h
     exact zero_ne_one h
    have nd:j.derivative.eval x≠0:=by
     rw[Yd,eval_mul,eval_C,eval_pow]
     exact mul_ne_zero g (pow_ne_zero _ ex)
    have nn:j.derivative≠0:=fun h=>nd (by rw[h,eval_zero])
    have h:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero j x nn
    rw[rootMultiplicity_eq_zero nd] at h
    omega
   ·rw[rootMultiplicity_eq_zero hy];omega
  have wa:C (jF.coeff 1)*(a*b)*jF=A^2*j:=by
   apply IsFractionRing.injective K[X] E
   change P*(ji (a*b)/ji jF)=m^2*ji j at yf
   change ji (C (jF.coeff 1)*(a*b)*jF)=ji (A^2*j)
   change m=ji A/ji jF at Af
   rw[Af] at yf
   unfold P at yf
   simp only[map_mul,map_pow] at yf ⊢
   field_simp [H] at yf
   linear_combination yf
  have eq:=congrArg (rootMultiplicity x) wa
  rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr g) wc) Mn),
   rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr g) wc),rootMultiplicity_mul wc,
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 An) Yn),pow_two,
   rootMultiplicity_mul (mul_ne_zero An An)] at eq
  change 2<=A.rootMultiplicity x
  omega
 exact⟨⟨d,e,A,wp,en,An,XA,wo,by rw[U,<-Af],highRoots,wg,by rw[<-Af];exact M,
  W,F,N⟩⟩
end
section
open Polynomial lY lY.kA Hv ujA
open Fl ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
local notation (priority:=high) "X" => Polynomial.X
private lemma hJE{F:Type*} [Field F]{a b:F[X]}
  (c:IsCoprime a b){x:F}(f:b.eval x=0):a.eval x≠0:=by
 intro d
 obtain⟨u,v,h⟩:=c
 have e:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,d,f,mul_zero,mul_zero,add_zero] at e
 exact zero_ne_one e
private lemma hAS(i:I):jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨line,mu,_⟩:=ue4
 have a:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:jF≠0:=fun z=>a (by rw[z,derivative_zero])
 have p:=(rootMultiplicity_pos b).mpr (ujw i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d
 omega
noncomputable def u4v (D:kA)(n d:K[X]):Finset I:=
 (ugY D).filter fun i=>n.eval (BinaryIRSProfile.domain i)≠D.y i*d.eval (BinaryIRSProfile.domain i)
private lemma hNR{D:kA}(S:pX D)(p q r n d:K[X])
  (F:D.gj 1≠0)(V:q≠0)(O:d≠0)(N:Ec S=ji n/ji d)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)(w:ji r=ji q*(Ec S)^2)
  (i:I)(hi:2<=D.k i)(s:D.k i<=4)(H:i∈u4v D n d):
  5*((d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)+1)+4*((D.k i:ℤ)-2)<=
    2*(q.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 let x:=BinaryIRSProfile.domain i
 let v:=Ec S
 let B:=D.gj 1
 let g:=n+d*C (D.y i)
 have G (P:K[X])(Pn:P≠0):ji P≠0:=fun z=>Pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have j:=(Finset.mem_filter.mp H).2
 have m:g.eval x≠0:=by
  intro z
  unfold g at z
  rw[eval_add,eval_mul,eval_C] at z
  exact j ((eq_neg_of_add_eq_zero_left z).trans (by rw[CharTwo.neg_eq,mul_comm]))
 have o:g≠0:=fun z=>m (by simp[z])
 let a:=v+ji (C (D.y i))
 have l:a=ji g/ji d:=by
  unfold a v g
  rw[N,map_add,map_mul]
  have:=G _ O
  field_simp<;>ring
 have c:a≠0:=l.symm ▸ div_ne_zero (G _ o) (G _ O)
 have f:ord x a=-(d.rootMultiplicity x:ℤ):=by
  rw[l,uo4 _ o O,rootMultiplicity_eq_zero m,Nat.cast_zero,zero_sub]
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let h:=D.f1.eval y
 let R:=r+q*y^2
 have b:ji R=ji q*a^2:=by
  simp only[R,a,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[w]
  dsimp only[v,y]
  ring
 have W:R≠0:=fun e=>mul_ne_zero (G _ V) (pow_ne_zero 2 c) (by rw[<-b,e,map_zero])
 have M:R^2=(B*h).derivative:=(urZ p q r y p2 q2 r2).2
 have hn:h≠0:=fun z=>pow_ne_zero 2 W (by rw[M,z,mul_zero,derivative_zero])
 have δn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have Q:a=ji U/ji δ:=by
  have:=G _ δn
  unfold a U v Ec y
  simp only[map_add,map_mul]
  change ji S.R/ji δ+ji (C (D.y i))=_
  field_simp<;>ring
 have un:U≠0:=fun z=>c (by rw[Q,z,map_zero,zero_div])
 have A:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain⟨hc,hb,_⟩:=u0q S i s y derivative_C A
 have T:=uw6 x B h U δ R (2*D.k i-2) (2*D.k i) un δn W M hb hc
 change min ((B.rootMultiplicity x:ℤ)+((2*D.k i:ℕ):ℤ))
  ((h.rootMultiplicity x:ℤ)+((2*D.k i-2:ℕ):ℤ))<=
   2*(R.rootMultiplicity x:ℤ)+ord x (ji U/ji δ) at T
 rw[<-Q,f] at T
 have u:=(le_rootMultiplicity_iff hn).mpr (djb i s y A)
 have t:=(le_rootMultiplicity_iff F).mpr (ul2 (D:=D) i)
 change 2*D.k i-1<=h.rootMultiplicity x at u
 change 2*D.k i-3<=B.rootMultiplicity x at t
 have ro:=congrArg (ord x) b
 rw[ord_algebraMap,sC _ (G _ V) (pow_ne_zero 2 c),tI _ c,ord_algebraMap,f] at ro
 change 5*((d.rootMultiplicity x:ℤ)+1)+4*((D.k i:ℤ)-2)<=2*(q.rootMultiplicity x:ℤ)
 omega
private lemma iAG{D:kA}(S:pX D)(q r n d:K[X])
  (N:q≠0)(M:d≠0)(A:IsCoprime n d)
  (w:Ec S=ji n/ji d)(O:r^2=(D.gj 1*D.gj 0).derivative)
  (m:ji r=ji q*(Ec S)^2)(x:L):
  5*((d.map jK).rootMultiplicity x:ℤ)<=2*((q.map jK).rootMultiplicity x:ℤ):=by
 let a:=d.map jK
 let b:=n.map jK
 let c:=q.map jK
 let f:=r.map jK
 let v:=extend jK (Ec S)
 change 5*(a.rootMultiplicity x:ℤ)<=2*(c.rootMultiplicity x:ℤ)
 by_cases h:a.rootMultiplicity x=0
 ·rw[h];omega
 have B:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr M
 have o:=(rootMultiplicity_pos B).mp (Nat.pos_of_ne_zero h)
 have g:b.eval x≠0:=hJE (A.map (mapRingHom jK)) o
 have H:b≠0:=fun z=>g (by simp[z])
 have C (p:L[X])(pn:p≠0):J p≠0:=fun z=>pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have l:v=J b/J a:=by
  simpa only[v,b,a,map_div₀,extend_algebraMap] using congrArg (extend jK) w
 have y:v≠0:=l.symm ▸ div_ne_zero (C _ H) (C _ B)
 have u:ord x v=-(a.rootMultiplicity x:ℤ):=by
  rw[l,uo4 _ H B,rootMultiplicity_eq_zero g,Nat.cast_zero,zero_sub]
 have k:J f=J c*v^2:=by
  simpa only[f,c,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) m
 have s:J c≠0:=C _ ((Polynomial.map_ne_zero_iff (jK).injective).mpr N)
 have t:J f≠0:=k ▸ mul_ne_zero s (pow_ne_zero 2 y)
 have e:=uy7 S 1 0
 rw[<-O,map_pow] at e
 have G:=congrArg (extend jK) e
 simp only[map_mul,map_pow,extend_algebraMap] at G
 have j:=congrArg (ord x) G
 change ord x ((J f)^2*v)=ord x (J _) at j
 rw[sC _ (pow_ne_zero 2 t) y,tI _ t,k,sC _ s (pow_ne_zero 2 y),
  tI _ y,ord_algebraMap,ord_algebraMap,u] at j
 omega
private lemma lu5(c b f tau e:ℤ)(k:0<=tau)(j:0<=e)
  (g:b=f+2*tau)(d:5*c<=2*b)(a:0< tau->tau-1<=e):
  c<=max 0 f+e:=by
 by_cases h:0< tau
 ·have:=a h
  omega
 ·omega
lemma l5M{D:kA}(S:pX D)(g:K[X])
  (data:fz7 S g)(bn:D.gj 1≠0)(qn:g≠0)
  (p r n d:K[X])(dn:d≠0)(wk:IsCoprime n d)(F:Ec S=ji n/ji d)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:g^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)(w:ji r=ji g*(Ec S)^2)
  (M: ∀ i,D.k i<=3):
  ((d.natDegree+(u4v D n d).card+D.n3:ℕ):ℤ)+max 0 (jO (Ec S)-1048575)<=
   (D.W_F:ℤ)-5242874+((D.n0+D.n1:ℕ):ℤ):=by
 let a:=uh4
 let s:=(u4v D n d).map a
 let O:=d.map jK
 let m:=g.map jK
 let f:=data.num.map jK
 let N:=data.den.map jK
 let u:=data.aF8.map jK
 let t:=jF.map jK
 let b:=J u/J t
 let o:=(f*N).derivative
 let q:=(Finset.univ.filter fun i:I=>D.k i=3).map a
 let c:=O.roots.toFinset∪(s∪q)
 let C:=((Finset.univ:Finset I)\ugY D).map a
 have W (p:K[X])(pn:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have wc (p:L[X])(pn:p≠0):J p≠0:=fun z=>pn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have Mn:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have df:o=((data.num*data.den).derivative).map jK:=by
  unfold o f N
  rw[<-Polynomial.map_mul,derivative_map]
 have wb:o≠0:=df.symm ▸ W _ data.derivative_ne
 have qf:J m=b*(J f)^2:=by
  simpa only[m,b,u,t,f,map_pow,map_mul,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.wronskian_form
 have wq:b≠0:=div_ne_zero (wc _ (W _ data.auxiliary_ne)) (wc _ (W _ Mn))
 have wd (x:L):(m.rootMultiplicity x:ℤ)=ord x b+2*(f.rootMultiplicity x:ℤ):=by
  have e:=congrArg (ord x) qf
  rw[ord_algebraMap,sC _ wq (pow_ne_zero 2 (wc _ (W _ data.cVv))),
   tI _ (wc _ (W _ data.cVv)),ord_algebraMap] at e
  norm_num only[Nat.cast_ofNat] at e
  exact e
 have A (x:L)(h:0<(f.rootMultiplicity x:ℤ)):
   (f.rootMultiplicity x:ℤ)-1<=o.rootMultiplicity x:=by
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (f*N) x wb
  rw[rootMultiplicity_mul (mul_ne_zero (W _ data.cVv) (W _ data.abU))] at e
  change f.rootMultiplicity x+N.rootMultiplicity x-1<=o.rootMultiplicity x at e
  omega
 let l (x:L):ℤ:=(O.rootMultiplicity x:ℤ)+(if x∈s then 1 else 0)
 have G (x:L):5*l x<=2*(m.rootMultiplicity x:ℤ):=by
  unfold l
  split_ifs with h
  ·obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp h
   have nh:=(Finset.mem_filter.mp ((Finset.mem_filter.mp hi).1)).2
   have e:=hNR S p g r n d bn qn dn F p2 q2 r2 w i nh (by have:=M i;omega) hi
   change 5*((((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+1)<=
    2*((m.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
   unfold m
   simp only[<-eq_rootMultiplicity_map (jK).injective]
   omega
  ·have e:=iAG S g r n d qn dn wk F r2 w x
   simp only[add_zero]
   exact e
 have wf (x:L)(_:x∈c):l x+(if x∈q then (1:ℤ) else 0)<=
   (ord x b).toNat+(o.rootMultiplicity x:ℤ):=by
  by_cases ht:x∈q
  ·rw[if_pos ht]
   obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp ht
   have hk:3<=D.k i:=le_of_eq (Finset.mem_filter.mp hi).2.symm
   have ha:1<=ord (a i) b:=by
    unfold b
    rw[uo4 _ (W _ data.auxiliary_ne) (W _ Mn)]
    change 1<=((u.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-
     (t.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
    unfold u t
    simp only[<-eq_rootMultiplicity_map (jK).injective]
    rw[hAS i]
    have h:=data.auxiliary_three i hk
    omega
   have ws:5*l (a i)+4<=2*(m.rootMultiplicity (a i):ℤ)\/l (a i)=0:=by
    have wl:i∈ugY D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    by_cases hm:i∈u4v D n d
    ·left
     have U:a i∈s:=Finset.mem_map.mpr ⟨i,hm,rfl⟩
     have h:=hNR S p g r n d bn qn dn F p2 q2 r2 w i
       (by omega) (by have:=M i;omega) hm
     unfold l
     rw[if_pos U]
     change 5*(((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)+1)+4<=
      2*((m.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)
     unfold m
     simp only[<-eq_rootMultiplicity_map (jK).injective]
     omega
    ·right
     have wa:a i∉s:=by
      intro h
      obtain⟨j,hj,eq⟩:=Finset.mem_map.mp h
      exact hm (a.injective eq ▸ hj)
     have ok:d.eval (BinaryIRSProfile.domain i)≠0:=by
      intro we
      have ne:=hJE wk we
      apply hm
      exact Finset.mem_filter.mpr ⟨wl,by rw[we,mul_zero];exact ne⟩
     unfold l
     rw[if_neg wa,add_zero]
     change (((d.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)=0
     rw[<-eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero ok,Nat.cast_zero]
   have eq:=wd (a i)
   have ct:=A (a i)
   by_cases hp:0<(f.rootMultiplicity (a i):ℤ)
   ·have h:=ct hp;omega
   ·omega
  ·rw[if_neg ht,add_zero]
   have e:=lu5 (l x) (m.rootMultiplicity x) (ord x b) (f.rootMultiplicity x)
    (o.rootMultiplicity x) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (wd x) (G x) (A x)
   omega
 have wj:=Finset.sum_le_sum wf
 have ds:=ujo O c Finset.subset_union_left
 have wr:O.natDegree=d.natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have ms:(c.filter (fun x=>x∈s))=s:=by
  ext x
  exact⟨fun h=>(Finset.mem_filter.mp h).2,
   fun h=>Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ h),h⟩⟩
 have wh:(∑ x∈c,if x∈q then (1:ℤ) else 0)=(D.n3:ℤ):=
  u8w D M c
   (show q⊆c from Finset.subset_union_right.trans Finset.subset_union_right)
 have wn:(∑ x∈c,l x)=(d.natDegree:ℤ)+s.card:=by
  simp only[l,Finset.sum_add_distrib,<-Nat.cast_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,nsmul_eq_mul,mul_one,ms,ds,wr]
 rw[Finset.sum_add_distrib,wn,wh,Finset.sum_add_distrib,<-Nat.cast_sum,<-Nat.cast_sum] at wj
 have T:=uj9 o c
 have R:o.natDegree=(data.num*data.den).derivative.natDegree:=by rw[df,natDegree_map_eq_of_injective (jK).injective]
 have Q (x:L): -(if x∈C then (1:ℤ) else 0)<=ord x b:=by
  unfold b
  rw[uo4 _ (W _ data.auxiliary_ne) (W _ Mn)]
  by_cases v: ∃ i:I,jK (BinaryIRSProfile.domain i)=x
  ·obtain⟨i,rfl⟩:=v
   change -(if a i∈C then (1:ℤ) else 0)<=(u.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)-
    (t.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)
   unfold u t
   simp only[<-eq_rootMultiplicity_map (jK).injective]
   rw[hAS i,Nat.cast_one]
   by_cases hi:2<=D.k i
   ·have wi:=(rootMultiplicity_pos data.auxiliary_ne).mpr (data.auxiliary_high_roots i hi)
    split_ifs<;>omega
   ·have U:a i∈C:=Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
     fun h=>hi (Finset.mem_filter.mp h).2⟩,rfl⟩
    rw[if_pos U]
    omega
  ·have h:=u0m x (fun i y=>v ⟨i,y⟩)
   change t.eval x≠0 at h
   rw[rootMultiplicity_eq_zero h,Nat.cast_zero,sub_zero]
   split_ifs<;>omega
 have H:(ratModel b).denom.natDegree<=C.card:=by
  let B:=(ratModel b).denom.roots.toFinset
  have e:=uxK b B Finset.Subset.rfl
  have lo (x:L)(_:x∈B):(-ord x b).toNat<=(if x∈C then 1 else 0):=by
   have h:=Q x
   split_ifs at h ⊢<;>omega
  have h:=Finset.sum_le_sum lo
  rw[e,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
  exact h.trans (Finset.card_le_card (fun x hx=>(Finset.mem_filter.mp hx).2))
 have wg:=mJr b c
 have wo:jO b=jO (Hj (St D))-2*(data.den.natDegree:ℤ):=by
  have eq:b=extend jK (ji data.aF8/ji jF):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  have wm (P:K[X])(h:P≠0):ji P≠0:=fun z=>h
   ((IsFractionRing.injective K[X] E) (by simpa using z))
  rw[eq,uec jK _ (div_ne_zero (wm _ data.auxiliary_ne) (wm _ Mn)),data.auxiliary_degree]
 have wp:((ratModel b).num.natDegree:ℤ)=jO b+(ratModel b).denom.natDegree:=by
  unfold jO RatFunc.intDegree
  omega
 have V:C.card=D.n0+D.n1:=by
  unfold C
  rw[Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
   BinaryIRSProfile.card_index,uk0]
  have h:=D.asJ
  change D.n0+D.n1+D.n2+D.n3=2097152 at h
  omega
 rw[R] at T
 rw[V] at H
 have mc:s.card=(u4v D n d).card:=Finset.card_map a
 rw[mc] at wj
 have de:=data.derivative_degree
 have ph:=data.odd_degree
 have pc:=data.plane_excess
 omega
