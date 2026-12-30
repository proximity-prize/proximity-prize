import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.NativePsi73
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option Elab.async false
set_option linter.all false
section ProofsTerminalCharge69
section UnitCapsBilling65
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
section
theorem RdZ {x:ℕ→ℚ} {z:ℚ} (row:DD2 x)
  (hz:z≤x 8)
  (Ac6:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6)
  (Rl:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6)
  (AIb:AMn x z)
  (ri:ufj x) (cor:url x) (le:AfX x)
  (ar:FkT (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6) (x 8-z)):C5x x z:=by
 by_contra RA
 unfold C5x A0H A0G uhL at RA
 push Not at RA
 obtain ⟨di,le2,op⟩:=RA
 obtain ⟨guardA,gw72,AY9,guardB,c3,c13,c15,c18,cu,four,extra,ev73,evX73,newPlus73⟩:=AIb
 have AYr:=FWk row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,OY,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold ufj Nc QY LV at ri
 unfold url Nc QY LV at cor
 unfold AfX at le
 rcases AYr with cc | ⟨c,p,bb⟩
 ·cases ar
  case aux16m0 b0 auxrow AFp=>
      unfold u7d at AFp
      rcases AFp with ⟨high,KX⟩ | ⟨joint,jle,Kw,lo77,GXq,KX,AYf⟩
      ·linarith only[high,KX,b0,guardA,Ac6,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa]
      ·rcases GXq with ⟨height77,FJ2⟩|FJ2<;>linarith
  all_goals linarith
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  cases ar
  case aux16m0 b0 auxrow AFp=>
      unfold u7d at AFp
      rcases AFp with ⟨high,KX⟩ | ⟨joint,jle,Kw,lo77,GXq,KX,AYf⟩
      ·linarith only[high,KX,b0,guardA,Ac6,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,c,p,bb]
      ·rcases GXq with ⟨height77,FJ2⟩|FJ2<;>linarith
  all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitCapsBilling65
end ProofsTerminalCharge69

section ProofsCompletePsi73
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
theorem ABt.uCZU (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0) (fd:Ou f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree):
  ∃ (mode:Branch) (oI:E),oI≠0∧H*Mb oI≤CyG mode Z Y∧
   (∀ x:F,FifthJet.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (Ou f/f)) (ord x oI)∧(1≤(e.rootMultiplicity x:ℤ)→0≤ord x oI))∧
   (∀ x:F,mode=.d→(ord x oI+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0)∧
  ∃ (d:ABt) (w:E),w≠0∧
   (d=.WV→∀ x:F,
    ((J.rootMultiplicity x:ℤ)=0→(e.rootMultiplicity x:ℤ)=0→ ord x f= -2→ -4≤ord x w)∧
    (mode=.d→(J.rootMultiplicity x:ℤ)=1→ ord x f=3→ -3≤ord x w))∧
   2*H*Mb w≤d.umu Z Y
    (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))∧
   (∀ x:F,ABt.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w)∧
    (d=.WV→(J.rootMultiplicity x:ℤ)=0→0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x w))∧
  ∃ (r:E),r≠0∧4*H*Mb r≤3*(8*Z+Y)∧
   (mode ≠ .z→d= .skip→∀ x:F,D1k (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain ⟨mode,oI,jetNZ,rich73,DP0,jetDiv72,jetLocal⟩:=
  SSQ J e hJ he ha WU f fn fd H Z Y hh hz hy Kw
 have one:Mb (1:E)=0:=by
  have:=CG5 (infinity F)
  change -Mb (1:E)=0 at this
  omega
 have Dzg:4*H*Mb (1:E)≤3*(8*Z+Y):=by rw[one,mul_zero,hz];positivity
 obtain ⟨d,N⟩:=us7 F
 have hx:∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (AAJ a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  AKm x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have Bbg (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact Kw i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain ⟨q1,q2⟩:=N.Joe (infinity F) ukv ip s J e
  (hx J hJ) (hx e he) hg P hp deg Bbg
 have localcap (x:F):=N.Jm8 (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
  f fn f1 hs.symm
 have multi42 (x:F):=N.Jm9 (finite x) ukv x (ep x)
  s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
  f fn f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have Dm9:2*H*Mb (1:E)≤ABt.umu .skip Z Y (H*(Mb f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[one,mul_zero];exact le_refl _
   have FEw:∀ x:F,ABt.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))∧(ABt.skip=ABt.WV→(J.rootMultiplicity x:ℤ)=0→
      0<(e.rootMultiplicity x:ℤ)→min 0 (ord x f)≤ord x (1:E)):=by
    intro x
    rw[← ep x J]
    exact ⟨⟨CG5 (finite x),(localcap x).2.2 az⟩,fun h=>by cases h⟩
   by_cases null:g2 s u=0
   ·have EZz:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:oA s u=0:=by unfold oA;rw[null,EZz,mul_zero,mul_zero,add_zero]
    refine ⟨.z,1,one_ne_zero,by rw[one,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,(fun h=>by cases h),Dm9,FEw,1,one_ne_zero,Dzg,fun h=>False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=CG5 (finite x)
    refine ⟨⟨h1,?_⟩,fun _=>h1.ge⟩
    intro hm
    have hd:(EGH F).dx (φ X)=1:=by
     change Ou (φ X)=1
     rw[ufU,derivative_X,map_one]
    have heq:d.d1 f=Ou f:=
     N.HeJ ukv (EGH F) hd f
    have pair:d.d1 (u*g s u)/(u*g s u)=Ou f/f:=by
     have hh:u*g s u*f=u^2:=by rw[←hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,heq] at h
     apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*Ou f)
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
    obtain ⟨_,us,ds⟩:=unit (by rw[ep];exact hm) (by rw[ep];exact WU x hm)
    exact HTR (finite x) s u un du us ds hg dd hd'
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
    refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.skip,1,one_ne_zero,(fun h=>by cases h),Dm9,FEw,
     t2 s u A,tw,?_,?_⟩
    ·have high: -3*P≤ -Mb (t2 s u A):=
      (N.G2f (infinity F) ukv ip s J e
       (hx J hJ) (hx e he) hg P hp deg Bbg).resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
    ·intro _ _ x
     rw[←ep x J]
     exact N.MxT (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
      f fn f1 hs.symm az tw
  ·have wn:BHN s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
   have nn:g2 s u≠0:=by
    intro null
    have EZz:g3 s u=0:=by
     unfold raw at z
     rw[null,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[GXp,null,EZz]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
   refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.aux,BHN s u A*t2 s u A,mul_ne_zero wn tw,(fun h=>by cases h),
    ?_,?_,1,one_ne_zero,Dzg,fun _ h=>by cases h⟩
   ·have high: -6*P≤ -Mb (BHN s u A):=q2.resolve_left wn
    have hi: -3*P≤ -Mb (t2 s u A):=
     (N.G2f (infinity F) ukv ip s J e
      (hx J hJ) (hx e he) hg P hp deg Bbg).resolve_left tw
    change 2*H*Mb (BHN s u A*t2 s u A)≤36*Z+5*Y
    rw[uc8 wn tw]
    linarith only[mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
   ·intro x
    rw[← ep x J]
    refine ⟨⟨(finite x).ord (BHN s u A),(finite x).ord (t2 s u A),
     (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h=>by cases h⟩
    ·intro hm _
     exact ((multi42 x hm).2.resolve_left wn)
    ·exact N.JnA (finite x) ukv x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
      f fn f1 hs.symm tw
 ·have wn:Aya s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
  have den:=pow_ne_zero 6 (hx e he)
  refine ⟨mode,oI,jetNZ,DP0,jetLocal,jetDiv72,.WV,Aya s u A/(φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,Dzg,fun _ h=>by cases h⟩
  ·intro _ x
   have K2:=N.SOq (finite x) ukv x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
    f fn f1 hs.symm
   dsimp only at K2
   rw[ep,ep] at K2
   constructor
   ·intro hj he' h2
    change -4≤(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,he',mul_zero,sub_zero]
    exact (K2.1 hj he' h2).resolve_left wn
   ·intro md hj h3
    change -3≤(finite x).ord _
    rw[(finite x).div wn den,(finite x).pow (hx e he),ep,WU x hj,mul_zero,sub_zero]
    exact (K2.2 (rich73 md) hj h3).resolve_left wn
  ·have high: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     ≤ -Mb (Aya s u A):=q1.resolve_left wn
   have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u= -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
   rw[uf,us] at high
   change -10*P+min 0 (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    ≤ -Mb (Aya s u A) at high
   have sub: -Mb (Aya s u A/(φ e)^6)= -Mb (Aya s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (Aya s u A/(φ e)^6)=(infinity F).ord (Aya s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div wn den,(infinity F).pow (hx e he),ip]
    norm_num
    <;>ring
   simp only[ABt.umu]
   rcases le_total (0:ℤ) (-Mb f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_left (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at high
    linarith only[mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
     le_max_right (0:ℤ) (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[←ep x J]
   rw[←ep x e]
   change ABt.upE .WV _ _ _ ((finite x).ord _)∧(_→_→_→_≤(finite x).ord _)
   rw[(finite x).div wn den,(finite x).pow (hx e he)]
   norm_num only [Nat.cast_ofNat]
   refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _=>((localcap x).1 wn).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
end ProximityPrize.SubmissionBinaryLower.FifthJet
end ProofsCompletePsi73
