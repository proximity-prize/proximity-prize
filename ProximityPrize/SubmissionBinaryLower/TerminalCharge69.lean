import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.NativePsi73
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option Elab.async false
set_option linter.all false
section ProofsTerminalCharge69
section UnitCapsBilling65
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table jZ
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
section
lemma lbB {x:ℕ→ℚ} {z:ℚ} (o:bcD x)
  (F:z<=x 8)
  (q:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6)
  (t:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6)
  (d:Xu x z)
  (ri:ufj x) (B:url x) (le:afU x)
  (O:cr5 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6) (x 8-z)):a8B x z:=by
 by_contra e
 unfold a8B akU akT uhL at e
 push Not at e
 obtain⟨di,wb,op⟩:=e
 obtain⟨v,R,U,w,c3,V,W,i,cu,Q,D,P,C,h⟩:=d
 have k:=aOB o
 obtain⟨n0,S,n3,p8,T,H,I,J,K,n,L,M,N,wc,_,_,_,s⟩:=o
 unfold lZ.uhg at n0
 unfold lZ.uhV at S
 unfold lZ.uhZ at n3
 unfold lZ.uhN at p8
 unfold lZ.uhl at T
 unfold lZ.uhW at H
 unfold lZ.uhP at I
 unfold lZ.uhX at J
 unfold lZ.uhh at K
 unfold lZ.uhY at n
 unfold lZ.uhi at L
 unfold lZ.uhj at M
 unfold lZ.uhk at N
 unfold akC kH at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)<=0:=by linarith only[s,n,S]
 have wa:z<=x 1:=F.trans T
 unfold ufj kH nJ jH at ri
 unfold url kH nJ jH at B
 unfold afU at le
 rcases k with cc | ⟨c,p,bb⟩
 ·cases O
  ·rename_i y b a
   unfold u7d at a
   rcases a with ⟨l,j⟩ | ⟨g,G,A,m,f,j,u⟩
   ·linarith
   ·linarith
  ·rename_i y b
   linarith
 ·unfold lZ.umR at c
  unfold lZ.utU at p
  cases O
  ·rename_i y b a
   unfold u7d at a
   rcases a with ⟨l,j⟩ | ⟨g,G,A,m,f,j,u⟩
   ·linarith
   ·linarith
  ·rename_i y b
   linarith
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitCapsBilling65
end ProofsTerminalCharge69
section ProofsCompletePsi73
namespace ProximityPrize.SubmissionBinaryLower.Gj
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
lemma KO.l4Z (J e:F[X]) (S:J≠0) (D:e≠0)
  (ha:(J*e).derivative≠0)
  (I: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (W:f≠0) (f1:f+1≠0) (fd:rationalDerivative f≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0<=Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=8*Z+Y)
  (deg:e.natDegree<=J.natDegree):
  ∃ (mode:Branch) (B:E),B≠0/\H*jO B<=a6f mode Z Y /\
   (∀ x:F,Gj.Local mode (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
    (ord x (rationalDerivative f/f)) (ord x B)/\(1<=(e.rootMultiplicity x:ℤ)->0<=ord x B)) /\
   (∀ x:F,mode=.d->(ord x B+2*(ord x f-(J.rootMultiplicity x:ℤ)+(e.rootMultiplicity x:ℤ)))%8=0) /\
  ∃ (d:KO) (w:E),w≠0 /\
   (d=.psi -> ∀ x:F,
    ((J.rootMultiplicity x:ℤ)=0->(e.rootMultiplicity x:ℤ)=0->ord x f= -2 -> -4<=ord x w) /\
    (mode=.d->(J.rootMultiplicity x:ℤ)=1->ord x f=3 -> -3<=ord x w)) /\
   2*H*jO w<=d.umu Z Y
    (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) /\
   (∀ x:F,KO.upE d (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1)) (ord x w) /\
    (d=.psi->(J.rootMultiplicity x:ℤ)=0->0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x w)) /\
  ∃ (r:E),r≠0/\4*H*jO r<=3*(8*Z+Y) /\
   (mode ≠ .z->d = .skip -> ∀ x:F,bAo (J.rootMultiplicity x:ℤ) (ord x f)
    (ord x (f+1)) (ord x r)):=by
 obtain⟨mode,B,M,wa,C,n,o⟩:=
  l5r J e S D ha I f W fd H Z Y hh hz hy cap
 have wb:jO (1:E)=0:=by
  have:=aO1 (infinity F)
  change -jO (1:E)=0 at this
  omega
 have b:4*H*jO (1:E)<=3*(8*Z+Y):=by rw[wb,mul_zero,hz];positivity
 obtain⟨d,N⟩:=us7 F
 have k: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)=-(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have m (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have V:A≠0:=k _ ha
 have un:u≠0:=div_ne_zero (k J S) (k e D)
 obtain⟨du,ns⟩:=N.u8P J e (k e D) ha
 obtain⟨s,hs⟩:=u1z (u4r ukv ns) (u/f)
 have L:g s u≠0:=by rw[<- hs];exact div_ne_zero un W
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have T (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)<=P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have Q:P*(4*H)<=8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 obtain⟨q1,q2⟩:=N.fs0 (infinity F) ukv ip s J e
  (k J S) (k e D) L P hp deg T
 have c (x:F):=N.fq9 (finite x) ukv x (m x)
  s J e (k J S) (k e D) V du ns L (fun t=> by rw[m];rw[m] at t;exact I x t)
  f W f1 hs.symm
 have K (x:F):=N.fra (finite x) ukv x (m x)
  s J e (k J S) (k e D) V du ns L (fun t=> by rw[m];rw[m] at t;exact I x t)
  f W f1 hs.symm
 by_cases z:raw s u=0
 ·by_cases az:alt s u=0
  ·have y:2*H*jO (1:E)<=KO.umu .skip Z Y (H*(jO f -
     4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by rw[wb,mul_zero];exact le_refl _
   have p: ∀ x:F,KO.upE .skip (J.rootMultiplicity x:ℤ) (ord x f) (ord x (f+1))
     (ord x (1:E))/\(KO.skip=KO.psi->(J.rootMultiplicity x:ℤ)=0 ->
      0<(e.rootMultiplicity x:ℤ)->min 0 (ord x f)<=ord x (1:E)):=by
    intro x
    rw[<- m x J]
    exact⟨⟨aO1 (finite x),(c x).2.2 az⟩,fun h=> by cases h⟩
   by_cases q:g2 s u=0
   ·have O:g3 s u=0:=by
     unfold raw at z
     rw[q,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    have dd:determinant s u=0:=by unfold determinant;rw[q,O,mul_zero,mul_zero,add_zero]
    refine⟨.z,1,one_ne_zero,by rw[wb,mul_zero];exact le_refl _,?_,(fun _ h=>by cases h),
     .skip,1,one_ne_zero,(fun h=>by cases h),y,p,1,one_ne_zero,b,fun h=> False.elim (h rfl)⟩
    intro x
    have h1:ord x (1:E)=0:=aO1 (finite x)
    refine⟨⟨h1,?_⟩,fun _=> h1.ge⟩
    intro hm
    have hd:(bE8 F).dx (φ X)=1:=by
     change rationalDerivative (φ X)=1
     rw[ufU,derivative_X,map_one]
    have wh:d.d1 f=rationalDerivative f:=
     N.dLJ ukv (bE8 F) hd f
    have wd:d.d1 (u*g s u)/(u*g s u)=rationalDerivative f/f:=by
     have hh:u*g s u*f=u^2:=by rw[<-hs];field_simp
     have h:=congrArg d.d1 hh
     rw[d.m1,d.sq1,wh] at h
     apply(div_eq_div_iff (mul_ne_zero un L) W).mpr
     linear_combination h-CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
    have hl:=d.rules.crl s u
    change d.d1 (u*g s u)/(u*g s u)=_ at hl
    rw[wd] at hl
    have wg:g s u+u*g1 s u≠0:=by
     intro h
     rw[h,zero_div,mul_zero] at hl
     exact div_ne_zero fd W hl
    rw[hl]
    have wf:=(N.uye (finite x) ukv x (m x) s J e
     (k J S) (k e D) V L).2.2.2.2.2.2
    obtain⟨_,us,ds⟩:=wf (by rw[m];exact hm) (by rw[m];exact I x hm)
    exact dyc (finite x) s u un du us ds L dd wg
   ·have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 V) q) L
    refine⟨mode,B,M,C,o,n,.skip,1,one_ne_zero,(fun h=>by cases h),y,p,
     t2 s u A,tw,?_,?_⟩
    ·have j: -3*P <=-jO (t2 s u A):=
      (N.diE (infinity F) ukv ip s J e
       (k J S) (k e D) L P hp deg T).resolve_left tw
     linarith only[mul_le_mul_of_nonneg_left j hh.le,Q]
    ·intro _ _ x
     rw[<-m x J]
     exact N.hJh (finite x) ukv x (m x)
      s J e (k J S) (k e D) V du ns L (fun t=> by rw[m];rw[m] at t;exact I x t)
      f W f1 hs.symm az tw
  ·have G:arl s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 6 V) az)
    (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 L))
   have nn:g2 s u≠0:=by
    intro q
    have O:g3 s u=0:=by
     unfold raw at z
     rw[q,zero_mul,add_zero] at z
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
    apply az
    rw[cU5,q,O]
    ring
   have tw:t2 s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 V) nn) L
   refine⟨mode,B,M,C,o,n,.aux,arl s u A*t2 s u A,mul_ne_zero G tw,(fun h=>by cases h),
    ?_,?_,1,one_ne_zero,b,fun _ h=> by cases h⟩
   ·have j: -6*P <=-jO (arl s u A):=q2.resolve_left G
    have hi: -3*P <=-jO (t2 s u A):=
     (N.diE (infinity F) ukv ip s J e
      (k J S) (k e D) L P hp deg T).resolve_left tw
    change 2*H*jO (arl s u A*t2 s u A)<=36*Z+5*Y
    rw[EU G tw]
    linarith only[mul_le_mul_of_nonneg_left j hh.le,mul_le_mul_of_nonneg_left hi hh.le,Q,hy]
   ·intro x
    rw[<- m x J]
    refine⟨⟨(finite x).ord (arl s u A),(finite x).ord (t2 s u A),
     (finite x).mul G tw,(c x).2.1 z G,?_,?_⟩,fun h=> by cases h⟩
    ·intro hm _
     exact((K x hm).2.resolve_left G)
    ·exact N.frb (finite x) ukv x (m x)
      s J e (k J S) (k e D) V du ns L (fun t=> by rw[m];rw[m] at t;exact I x t)
      f W f1 hs.symm tw
 ·have G:akQ s u A≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 10 V) z)
   (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 L))
  have U:=pow_ne_zero 6 (k e D)
  refine⟨mode,B,M,C,o,n,.psi,akQ s u A/(φ e)^6,div_ne_zero G U,?_,?_,?_,1,one_ne_zero,b,fun _ h=> by cases h⟩
  ·intro _ x
   have l:=N.l06 (finite x) ukv x (m x)
    s J e (k J S) (k e D) V du ns L (fun t=> by rw[m];rw[m] at t;exact I x t)
    f W f1 hs.symm
   dsimp only at l
   rw[m,m] at l
   constructor
   ·intro hj wc h2
    change -4<=(finite x).ord _
    rw[(finite x).div G U,(finite x).pow (k e D),m,wc,mul_zero,sub_zero]
    exact(l.1 hj wc h2).resolve_left G
   ·intro md hj h3
    change -3<=(finite x).ord _
    rw[(finite x).div G U,(finite x).pow (k e D),m,I x hj,mul_zero,sub_zero]
    exact(l.2 (wa md) hj h3).resolve_left G
  ·have j: -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
     <=-jO (akQ s u A):=q1.resolve_left G
   have uf:u/g s u=f:=by rw[<-hs];exact div_div_cancel₀ un
   have us:(infinity F).ord u=-(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
    unfold u
    rw[(infinity F).div (k J S) (k e D),ip,ip];omega
   rw[uf,us] at j
   change -10*P+min 0 (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
    <=-jO (akQ s u A) at j
   have we: -jO (akQ s u A/(φ e)^6)= -jO (akQ s u A)+6*(e.natDegree:ℤ):=by
    change (infinity F).ord (akQ s u A/(φ e)^6)= (infinity F).ord (akQ s u A)+6*(e.natDegree:ℤ)
    rw[(infinity F).div G U,(infinity F).pow (k e D),ip]
    norm_num
    <;> ring
   simp only[KO.umu]
   rcases le_total (0:ℤ) (-jO f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
   ·rw[min_eq_left v] at j
    linarith only[mul_le_mul_of_nonneg_left j hh.le,congrArg (H*·) we,hz,Q,
     le_max_left (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
   ·rw[min_eq_right v] at j
    linarith only[mul_le_mul_of_nonneg_left j hh.le,congrArg (H*·) we,hz,Q,
     le_max_right (0:ℤ) (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·intro x
   rw[<-m x J]
   rw[<-m x e]
   change KO.upE .psi _ _ _ ((finite x).ord _)/\(_->_->_->_<=(finite x).ord _)
   rw[(finite x).div G U,(finite x).pow (k e D)]
   norm_num only[Nat.cast_ofNat]
   refine⟨⟨((c x).1 G).1,?_⟩,fun _=> ((c x).1 G).2⟩
   intro hm _
   exact le_sub_iff_add_le.mpr ((K x hm).1.resolve_left G)
