import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.NativePsi73
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsTerminalCharge69
section UnitCapsBilling65
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
section
theorem uB73 {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
 (hz:z<=x 8)
 (short39:1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (tight42:1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (extra65:StableGuard63 x z)
 (ri:ufj x) (cor:url x) (le:lossE x)
 (ar:DirectCaps70 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6) (x 8-z)):terminalPrices x z:=by
 exfalso
 obtain ⟨short41b,wr72,highPeak72,short63,_,_,_,_,_,_,_,_,_,_,_,_⟩:=extra65
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,_,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 unfold url qDegree uDegree yDegree at cor
 cases ar with
 | aux16m0 b0 _ credit =>
  rcases credit with ⟨high,pay⟩ | ⟨joint,loY,_,_,band,pay,_⟩
  ·have impossible:(7531599137:ℚ)<=0:=by
    linear_combination
     1134560*p8+2113840*p9+2577760*p10+1134560*p11+2577760*p15+463920*p17
     + 11136*short41b+8603999*high+4*pay
   norm_num at impossible
  rcases band with ⟨wide,fee⟩ | fee
  ·have impossible:(1671851932599388000:ℚ)<=0:=by
    linear_combination
     41305027256000*n3+505964016936000*p8+770805789516000*p9+794882314296000*p10
     + 505964016936000*p11+794882314296000*p15+24076524780000*p17+225798272000*tight42
     + 2537147206144*wr72+31359382560*highPeak72+14413808548125*b0+4609500*pay
     + 696946278306250*wide+3760717425500*fee
   norm_num at impossible
  ·have impossible:(14880037151800:ℚ)<=0:=by
    linear_combination
     19354611200*n0+32929587200*p8+50166308800*p9+51733369600*p10+32929587200*p11
     + 51733369600*p15+1567060800*p17+236800*s+118400*cor+181862400*short41b
     + 938093625*b0+35500727214*loY+300*pay+1409810112*fee
   norm_num at impossible
 | skip b0 skip =>
  rcases disj with cc | ⟨c,p,bb⟩
  ·have impossible:(2124510300:ℚ)<=0:=by
    linear_combination
     4392582*n0+271752*n1+701100*p9+865100*p10+69700*p11+139400*p13
     + 528900*p14+865100*p15-139400*p16+164000*p17+66*tight42+3255*short63
     + 139400*cc+123000*b0+6150*skip
   norm_num at impossible
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   have impossible:(160983712:ℚ)<=0:=by
    linear_combination
     323160*n0+19440*n1+68050*p9+52512*p11+341*p12+35610*p13+38244*p14
     - 68732*p16+120*s+240*short63+34707*c+34025*p+16561*bb+26374*b0
     + 444*skip
   norm_num at impossible
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitCapsBilling65
end ProofsTerminalCharge69
section ProofsCompletePsi73
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" =>FractionRing F[X]
local notation "φ" =>algebraMap F[X] E
theorem Trial.uCZU (J e:F[X]) (hJ:J≠0) (he:e≠0)
 (ha:(J*e).derivative≠0)
 (cop: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
 (f:E) (fn:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
 (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0<=Y)
 (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)
 (deg:e.natDegree<=J.natDegree):
 ∃ (mode:Branch) (jet:E),jet≠0/\H*spatialDegree jet<=Price mode Z Y/\
  (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
   (ord x (rationalDerivative f/f)) (ord x jet)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x jet))/\
  (∀ x:F,mode=.d->(ord x jet+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0)/\
 ∃ (d:Trial) (w:E),w≠0/\
  (d=.psi->∀ x:F,
   ((J.rootMultiplicity x:ℤ)=0->(e.rootMultiplicity x:ℤ)=0->ord x f=-2->-4<=ord x w)/\
   (mode=.d->(J.rootMultiplicity x:ℤ)=1->ord x f=3->-3<=ord x w))/\
  2*H*spatialDegree w<=d.umu Z Y
   (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))/\
  (∀ x:F,Trial.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w)/\
   (d=.psi->(J.rootMultiplicity x:ℤ)=0->0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x w))/\
 ∃ (r:E),r≠0/\4*H*spatialDegree r<=3*(8*Z+Y)/\
  (mode ≠ .z->d=.skip->∀ x:F,Skip41 (J.rootMultiplicity x:ℤ) (ord x f)
   (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,jet,jetNZ,rich73,jetCap,jetDiv72,jetLocal⟩:=
  uCZx J e hJ he ha cop f fn fd H Z Y hh hz hy cap
 have one:spatialDegree (1:E)=0:=by
  have:=one_zero (infinity F)
  change -spatialDegree (1:E)=0 at this
  omega
 have trivialCap:4*H*spatialDegree (1:E)<=3*(8*Z+Y):=by rw[one,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have hx: ∀ P:F[X],P≠0->φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)=-(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have hg:g s u≠0:=by rw[<- hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.uAgz (infinity F) ukv ip s J e
  (hx J hJ) (hx e he) hg P hp deg cap'
 have localcap (x:F):=N.uAeV (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.uAeW (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact cop x t)
  f fn f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have skipInfo:2*H*spatialDegree (1:E)<=Trial.umu .skip Z Y (H*(spatialDegree f -
    4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero];exact le_refl _
   have skipLocal: ∀ x:F,Trial.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (1:E))/\(Trial.skip=Trial.psi->(J.rootMultiplicity x:ℤ)=0->
     0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[<- ep x J]
    exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h=>by cases h⟩
   by_cases null:g2 s u=0
   ·have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[null,null3,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[one,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,(fun h=>by cases h),skipInfo,skipLocal,1,one_ne_zero,trivialCap,fun h=>False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=one_zero (finite x)
    refine ⟨⟨h1,?_⟩,fun _=>h1.ge⟩
    intro hm
    have hd:(nativeDerivative F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[ufU,derivative_X,map_one]
    have heq:d.d1 f=rationalDerivative f:=
     N.d1_eq ukv (nativeDerivative F) hd f
    have pair:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have hh:u*g s u*f=u^2:=by rw[<-hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,heq] at h
     apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.normalized_log s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[pair] at hl
    have hd':g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd fn hl
    rw[hl]
    have unit:=(N.uye (finite x) ukv x (ep x) s J e
     (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
    obtain ⟨_,us,ds⟩:=unit (by rw[ep];exact hm) (by rw[ep];exact cop x hm)
    exact zero_local (finite x) s u un du us ds hg dd hd'
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.skip,1,one_ne_zero,(fun h=>by cases h),skipInfo,skipLocal,
     t2 s u A,tw,?_,?_⟩
    ·have high: -3*P<=-spatialDegree (t2 s u A):=
      (N.uAFi (infinity F) ukv ip s J e
       (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
    ·intro _ _ x
     rw[<-ep x J]
     exact N.uAu1 (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm az tw
  ·have wn:auxV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have null3:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[alt_eq,null,null3]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,(fun h=>by cases h),
    ?_,?_,1,one_ne_zero,trivialCap,fun _ h=>by cases h⟩
   ·have high: -6*P<=-spatialDegree (auxV s u A):=q2.resolve_left wn
    have hi: -3*P<=-spatialDegree (t2 s u A):=
     (N.uAFi (infinity F) ukv ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
    change 2*H*spatialDegree (auxV s u A*t2 s u A)<=36*Z+5*Y
    rw[uc8 wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[<- ep x J]
    refine ⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h=>by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·exact N.uAeX (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact cop x t)
      f fn f1 hs.symm tw
 ·have wn:psiV s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,jet,jetNZ,jetCap,jetLocal,jetDiv72,.psi,psiV s u A/(φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,trivialCap,fun _ h=>by cases h⟩
  ·intro _ x
   have local73:=N.uCTY (finite x) ukv x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact cop x t)
    f fn f1 hs.symm
   dsimp only at local73
   rw[ep,ep] at local73
   constructor
   ·intro hj he' h2
    change -4<=(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,he',mul_zero,sub_zero]
    exact (local73.1 hj he' h2).resolve_left wn
   ·intro md hj h3
    change -3<=(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,cop x hj,mul_zero,sub_zero]
    exact (local73.2 (rich73 md) hj h3).resolve_left wn
  ·have high: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
    <=-spatialDegree (psiV s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[<-hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u=-(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
   rw[uf,us] at high
   change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    <=-spatialDegree (psiV s u A) at high
   have sub: -spatialDegree (psiV s u A/(φ e)^6)=-spatialDegree (psiV s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (psiV s u A/(φ e)^6)=(infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
   <;>ring
   simp only[Trial.umu]
   rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[<-ep x J]
   rw[<-ep x e]
   change Trial.upE .psi _ _ _ ((finite x).ord _)/\(_->_->_->_<=(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _=>((localcap x).1 wn).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
end ProximityPrize.SubmissionBinaryLower.FifthJet
end ProofsCompletePsi73
