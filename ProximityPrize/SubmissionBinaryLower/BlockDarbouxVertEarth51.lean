import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false
set_option linter.all false
section UnitBlockFourthTNodeReady50
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:pX D} {t:K[X]}
section
theorem iPs (h g v A B F l m n N κ:K[X])
  (tv:t=g*v)
  (a:(v*h^2)^2*h∣op A κ (N*(B*mix A B F (v*l) m n+F*base A B F))):
  let a:=t^4*(g*A)
  let b:=t^2*(g*B)
  let c:=g*F
  t^18*g^5*h^5∣op a κ (N*(b*mix a b c l (t*(g*m)) (t^3*(g*n))+c*base a b c)):=by
 dsimp only
 rw[cdM,cRi]
 let J:=N*g^2*(B*mix A B F (t*l) (g*m) (g*n)+g^2*F*base A B F)
 have e:N*(t^2*(g*B)*(t^6*g^2*mix A B F (t*l) (g*m) (g*n))+g*F*(t^8*g^4*base A B F)) =
   (t^2)^4*(g*J):=by unfold J;ring
 rw[e,HE.Iu.NO.Equiv.fTz,ukk _ _ _
  _ (ufG _) (uku _),mul_comm g A,TD.adR.eha]
 have ej:J=g^4*(N*(B*mix A B F (v*l) m n+F*base A B F)):=by
  unfold J;rw[tv,u7n];ring
 obtain ⟨W,hw⟩:=a
 exact ⟨W,by rw[ej,ukk _ _ _ _ (ufG _) (uku _),hw,tv];ring⟩
theorem fO9 {H m t g h J F L₀ v:K[X]}
  (cp:IsCoprime t H) (gn:g≠0) (tv:t=g*v)
  (pm:t*h∣H*(m+t*J)+L₀*(g*F)):
  ∃a:K[X],m=g*a∧v*h∣H*(a+v*J)+L₀*F:=by
 have gt:g∣t:=by rw[tv];exact dvd_mul_right _ _
 have gf:=(dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right g F) L₀)).mp
  ((dvd_mul_of_dvd_left gt _).trans pm)
 obtain ⟨a,ma⟩:=(dvd_add_left (dvd_mul_of_dvd_left gt J)).mp
  ((cp.of_isCoprime_of_dvd_left gt).dvd_of_dvd_mul_left gf)
 refine ⟨a,ma,(mul_dvd_mul_iff_left gn).mp ?_⟩
 rw[tv,ma] at pm
 convert pm using 1<;>ring
open Ew
theorem hKI (s:pX D):
  let a:=D.gj 2
  let b:=D.gj 1
  let c:=D.gj 0
  let M:=mix a b c (Mi D 0) (Mi D 1) (Mi D 2)
  let L₁:=base a b c
  D.ResY=a*M^2+b*M*L₁+c*L₁^2:=by
 obtain ⟨p,hp⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨q,hq⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨r,hr⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 let M:=mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
 let L₁:=base (D.gj 2) (D.gj 1) (D.gj 0)
 have e:L₁*s.R^2=(delta s)^2*M:=by
  unfold L₁ M base mix
  rw[add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   LS s 2 0,LS s 2 1,LS s 1 0]
  ring
 have en:ji (delta s)≠0:=fun v=>uiH s
  ((IsFractionRing.injective K[X] RatK) (by simpa using v))
 have em:ji M=ji L₁*(Ec s)^2:=by
  change _=_*(ji s.R/ji (delta s))^2
  rw[div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ en),←map_pow,←map_pow,
   ←map_mul,←map_mul,e,mul_comm]
 have eL:L₁=(p^2+q*r)^2:=by unfold L₁ base;rw[hp,hq,hr,add_pow_char _ _ 2,mul_pow]
 have res:=egH s (ji p) (ji q) (ji r) 1 (ji (p^2+q*r))
  (by rw[hp,map_pow]) (by rw[hq,map_pow]) (by rw[hr,map_pow])
  (by rw[one_pow,one_mul,map_add,map_pow,map_mul])
 rw[(unF s).1] at res
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at res
 change D.ResY=D.gj 2*M^2+D.gj 1*M*L₁+D.gj 0*L₁^2
 apply (IsFractionRing.injective K[X] RatK)
 change ji D.ResY=ji _
 simp only[map_add,map_mul,map_pow,em,eL] at res ⊢
 rw[res]
 ring
theorem mMb (s:pX D) (tp:uh7 D t) (ct:adH D)
  (h g:K[X]) (hd:h.derivative=1) (hm:h∣jF) (ht:h∣t) (hf:h∣D.gj 0) (ge:g=EuclideanDomain.gcd t (D.gj 0))
  (p:aDS D t h):
  (∀f:DF s,f.C0.derivative=0→t^18*g^5*h^5∣f.E*f.C0^2)∧t^19*g^6*h^6∣D.ResY:=by
 have hg:h∣g:=by rw[ge];exact EuclideanDomain.dvd_gcd ht hf
 obtain ⟨r,re,rt,_,rc,rp⟩:=eeQ tp ct
 rw[←ge] at re
 subst r
 have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn rt
 obtain ⟨v,tv⟩:=rt
 have d0 (A:K[X]) (k:t^2*h∣(t*p.H*A).derivative):t^2∣(t*p.H*A).derivative:=
  (dvd_mul_right _ h).trans k
 obtain ⟨A,aa⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pa) (d0 _ p.pc))
 obtain ⟨B,bb⟩:=rp _ (uw3 tp.tn p.hc (d0 _ p.pb) (d0 _ p.pc))
 obtain ⟨F,ec⟩:=rc
 have ea:=p.ea;have eb:=p.eb;have pa:=p.pa;have pb:=p.pb;have pc:=p.pc;have pl:=p.pl
 have pm:=p.pm;have pn:=p.pn;have pz:=p.pz
 rw[aa] at ea pa pz
 rw[bb] at eb pb
 rw[ec] at pc pl
 rw[ec,mul_assoc t p.B.derivative] at pm
 rw[bb,mul_assoc t p.A.derivative] at pn
 obtain ⟨m,mm,h0⟩:=fO9 p.hc gn tv pm
 obtain ⟨n,nn,h1⟩:=fO9 p.hc gn tv pn
 rw[bb,←mul_assoc v] at h0
 rw[aa,←mul_assoc v] at h1
 have em:=p.em;have en:=p.en
 rw[mm] at em
 rw[nn] at en
 have fz:v*h∣p.L0*A:=by
  apply (mul_dvd_mul_iff_left gn).mp
  rwa [←mul_assoc,←tv,mul_left_comm g]
 obtain ⟨core,div⟩:=iCd s h g v A B F (Mi D 0) m n p.H p.L0 p.y tp.tn gn tv hd hm hg ea eb ec rfl em en p.hc
  (mLk gn tv ec ge) p.ld p.yd pa pb pc pl h0 h1 fz
 constructor
 case right=>
  rw[hKI s,ea,eb,ec,em,en,cdM,cRi,tv,u7n]
  obtain ⟨W,hw⟩:=div
  refine ⟨W,?_⟩
  linear_combination g^25*v^16*hw
 intro f fc
 have cp:=ctE tp
 have cg:IsCoprime t (loc (ueL s)):=cp.of_isCoprime_of_dvd_right
  (HE.Iu.ccS s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (HE.Iu.ccS s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left (show g∣t from ⟨v,tv⟩)
 apply ((cc.pow_left.mul_left cr.pow_left).mul_left (cc.of_isCoprime_of_dvd_left ht).pow_left).dvd_of_dvd_mul_left
 rw[←esK f fc,ea,eb,ec,em,en]
 exact iPs h g v A B F _ _ _ _ _ tv (core f)
end
section
open Ew.Ns ubr.HE.Iu.NO.uez
attribute [local irreducible] uhK
end
section
open Ew.Ns ubr.HE.Iu.NO.uez
attribute [local irreducible] uhK
theorem hNV (s:pX D) (tp:uh7 D t) (ct:Ew.adH D)
  (g:K[X]) (ge:g=EuclideanDomain.gcd t (D.gj 0)) (i:I)
  (hk:D.k i=1) (hx:t.eval (BinaryIRSProfile.domain i)=0)
  (p:aDS D t (X-C (BinaryIRSProfile.domain i))):
  (∀f:DF s,f.C0.derivative=0→t^18*g^5*(X-C (BinaryIRSProfile.domain i))^5∣f.E*f.C0^2) ∧
  t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.ResY:=by
 have hd:(X-C (BinaryIRSProfile.domain i):K[X]).derivative=1:=by rw[map_sub,derivative_C,derivative_X,sub_zero]
 have hf:X-C (BinaryIRSProfile.domain i)∣D.gj 0:=by
  have q0:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,p.ea,p.eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 exact mMb s tp ct _ g hd (dvd_iff_isRoot.mpr (ujw i)) (dvd_iff_isRoot.mpr hx) hf ge p
theorem epA (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D t) (LS:aDZ D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i)))):
  ∃A:Finset I,loc A∣t∧A.card=Df D t∧t^18*(EuclideanDomain.gcd t (D.gj 0))^5*(loc A)^5∣f.E*f.C0^2:=by
 obtain ⟨g,ge,gt,_,dvd⟩:=lpM f fc tp LS ct
 let A:=Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
 have at':loc A∣t:=by
  rw[←pow_one (loc A)]
  apply umV
  intro i hi
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2
 refine ⟨A,at',rfl,?_⟩
 rw[←ge]
 have nn:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 (ne_zero_of_dvd_ne_zero tp.tn gt))
 obtain ⟨W,hw⟩:=dvd
 rw[hw]
 apply mul_dvd_mul (dvd_refl _)
 apply umV
 intro i hi
 obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
 obtain ⟨p⟩:=nodes i hk hx
 have charge:=(hNV s tp ct g ge i hk hx p).1 f fc
 rw[hw] at charge
 exact (mul_dvd_mul_iff_left nn).mp charge
theorem l6F (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D t) (LS:aDZ D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+11*D.n3+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=epA f fc tp LS ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=dxE r cp
 have q:=dxE t (ctE tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (aAh D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (bsk f)
 have kO:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (Ox A))
 rw[natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (Ox _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (Ox A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,ada,ada] at kO
 have pe:(aAh D).card=D.n3:=by unfold aAh n3;congr 1
 rw[pe,ae] at kO
 unfold h at kO
 omega
theorem hBq (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D t) (LS:aDZ D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+11*D.n3+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=l6F f fc tp LS ct nodes rn un ur rt cp d
 have b:=hQh f H M
 omega
end
section
theorem mkt (t h A B F l m n H L₀:K[X]) (tn:t≠0) (ht:h∣t)
  (cp:IsCoprime t H)
  (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
  (pc:t^2∣(t*H*(h*F)).derivative)
  (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)):
  let a:=t^4*(h*A)
  let b:=t^2*(h*B)
  let c:=h*F
  let M:=mix a b c l (t*m) (t^3*n)
  let L₁:=base a b c
  t^19*h^6∣a*M^2+b*M*L₁+c*L₁^2:=by
 dsimp only
 rw[cdM,cRi]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have jS (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative):
   v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,RA,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=hza vn cv (jS A pa) (jS B pb) (jS F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨m₀,hm,pm₀⟩:=ehv (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,hn₀,pn₀⟩:=ehv (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=fto (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 have dw:=hAQ (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 let M:=mix A B F (v*l) m₀ n₀
 let L₁:=base A B F
 have div:v^3∣A*M^2+B*M*L₁+F*L₁^2:=by
  rw[pow_succ v 2,pow_two M,←mul_assoc A]
  exact dvd_add (dvd_add (mul_dvd_mul dm dw)
   (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right dw _)))
    (by rw[pow_two L₁];exact dvd_mul_of_dvd_right (mul_dvd_mul db ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
 obtain ⟨W,hw⟩:=div
 refine ⟨W,?_⟩
 rw[hm,hn₀,hv,u7n]
 unfold M L₁ at hw
 linear_combination h^25*v^16*hw
theorem mKS (s:pX D) (n:ugW.Normal D t) (LS:aDZ D t):
  t^19*n.G^6∣D.ResY:=by
 obtain ⟨A,B,m,N,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=LS
 have h1:A=n.G*n.A:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (ha.symm.trans n.a)
 have h2:B=n.G*n.B:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (hb.symm.trans n.b)
 rw[hKI s]
 rw[n.a,n.b,n.c,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[n.c] at pc pm
 exact mkt _ _ _ _ _ _ _ _ _ _ n.tn n.gt cH pa pb pc pm pn pz
theorem fwl (s:pX D) (n:ugW.Normal D t) (LS:aDZ D t)
  (tp:uh7 D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i)))):
  Ew.Ns.u3g D t n.G:=by
 refine ⟨n.ehT,mKS s n LS,?_⟩
 intro i hk hx
 obtain ⟨p⟩:=nodes i hk hx
 have div:n.G∣EuclideanDomain.gcd t (D.gj 0):=EuclideanDomain.dvd_gcd n.gt ⟨_,n.c⟩
 exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd div 6)) (dvd_refl _)).trans
  (hNV s tp ct _ rfl i hk hx p).2
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open jZ
theorem uw8 (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:TD.ueG S 84 f.a)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t):
  ∀i:I,(x.d u.z u.hz.mem).D.k i=1→ v.t.eval (BinaryIRSProfile.domain i)=0→
    Nonempty (aDS (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 intro i hk ht
 exact u.iGY x hq rt pa tp i (by rwa [←(x.d u.z u.hz.mem).orders]) ht
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockFourthTNodeReady50

section UnitBlockDarbouxPushSignal51
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix Di:ℕ}
theorem l6Z (ct:adH D) (tp:uh7 D t)
  (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix Di)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
   ∃ (A B:K→ K[X]) (g:K[X]),ME D V A B r t u g ix Di ∧
     ∀i∈V,∃c:K[X],c≠0∧IsCoprime r c∧P i=c*A i∧S i=c*B i:=by
 obtain ⟨n⟩:=ugW.ftN ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb XA using fun i (hi:i∈V)=>cLq (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0∧B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):acq D (P i) (S i*t)=(d i)^4*acq D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,f9Z]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,?_,fun i hi=>⟨d i,(dn i hi).1,(cr i hi).symm,pa i hi,sb i hi⟩⟩
 refine ⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,XA,?_,?_,?_,?_,?_,?_⟩
 ·intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 ·intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,djN] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact dH6 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact dH6 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.aXr (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  have hh:=b.many i (sub hi)
  have mm:1478981<=(uff D (P i) (S i*t) t).card+Di:=by clear*-hh;omega
  apply mm.trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 420000
section
set_option maxRecDepth 11000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
structure bdu (s:pX D) (r t u:K[X]) (ix jS ℓ:ℕ) (bonus:ℕ:=0):Prop where
 capMass:ℓ≤D.n0
 du:u.natDegree≤ r.natDegree
 ac8:uol (cost D) r.natDegree t.natDegree ix
 a2o:5087647629+41100*D.n3+5100*(off s).card+202775*ix+277338*r.natDegree+52022*u.natDegree+
     354475*t.natDegree+61622*(EuclideanDomain.gcd t (D.gj 0)).natDegree+212144*ℓ+212144*Df D t+1500*(ME.aO7 D).card <
     21453*cost D+21906*D.n1+383976*jS+25106*D.n0+305600*bonus
 limit:21*(ℓ+Df D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4≤141400
 time:21*(ℓ+Df D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4+cost D+
     4*D.n0+2*D.n1+2*Df D t+4*r.natDegree+u.natDegree+t.natDegree ≤492100 ∧
    7063000+4*D.n0+2*D.n1+2*Df D t+4*r.natDegree+u.natDegree+t.natDegree≤7147142+cost D ∧
    cost D+2*(4*D.n0+2*D.n1+2*Df D t+4*r.natDegree+u.natDegree+t.natDegree)+4*r.natDegree+17*t.natDegree+ix≤662814
 Ov:ix=0 ∨ ubr.HE.Iu.NO.uez.uj3 D ix
def bdW (D:kA) (ℓ:ℕ) (t:K[X]):=2560+ℓ+Df D t
def bno (D:kA) (ℓ:ℕ) (t u g:K[X]):=
  21*(ℓ+Df D t)+8*(u.natDegree+g.natDegree)+2*t.natDegree+4
def aLE (D:kA):=cost D-160000
def a5T (D:kA) (ℓ:ℕ) (r t u g:K[X]):=
  2*D.n0+2*ℓ+2*D.n1+2*Df D t+4*r.natDegree+u.natDegree+g.natDegree
def u4P (D:kA) (ℓ:ℕ) (r t u g:K[X]):=
  7307142+aLE D-a5T D ℓ r t u g
def uxd (D:kA) (ℓ:ℕ) (t u g:K[X]) (jS width:ℕ):=
  64362820+8*aLE D+6*jS-(bno D ℓ t u g+width)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ jS ℓ bonus:ℕ} {s:pX D}
variable (a:ME D U P S r t u g ix (bdW D ℓ t)) (ok:bdu s r t u ix jS ℓ bonus)
variable {F:Bool→ u9q} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:ezn D U P S r t u g (bdW D ℓ t) F dL y T)
variable (p:eJK D U P S t ix δ h' f' R dL y J)
include a ok in
theorem u6j {width:ℕ} (hw:width≤3700):
  aLE D+3*1476421=4*1048575+cost D+74963 ∧
  uxd D ℓ t u g jS width+(bno D ℓ t u g+width)=64362820+8*aLE D+6*jS ∧
  bno D ℓ t u g+width≤145100∧7063000≤ u4P D ℓ r t u g:=by
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have lim:=ok.limit
  have lo:=ok.ac8.tlo
  have tm:=And.intro ok.capMass ok.time
  unfold u4P a5T uxd aLE bno
  omega
include a ok in
theorem fzz {Z₀ width:ℕ}
  (pay:7307142+aLE D+31≤Z₀+a5T D ℓ r t u g)
  (band:10100*width+22*(7307142+aLE D+31)≤22*(Z₀+a5T D ℓ r t u g)+10100*31 ∨ 5124447629+41100*D.n3+5100*(off s).card+202775*ix+277338*r.natDegree+52022*u.natDegree+
     354475*t.natDegree+61622*(EuclideanDomain.gcd t (D.gj 0)).natDegree+212144*ℓ+212144*Df D t+1500*(ME.aO7 D).card <
     21453*cost D+21906*D.n1+383976*jS+25106*D.n0+305600*bonus)
  (hw:width≤3700)
  (de:δ≤2)
  (f:39*(F false).cost+11*(F true).cost+50*(503*D.n0+439*D.n1)+
      50*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) ≤
    50*(1755*2097152+822*D.n3+30*(ME.aO7 D).card+102*(off s).card+64*D.ResY.natDegree))
  (l:39*(R false).cost+11*(R true).cost+50*64*(D.ResY.natDegree+16*ix+4) ≤
    50*64*((20*1048575+9*cost D-4)+9*δ)):
  uol.cL8 (cost D) r.natDegree t.natDegree ix δ (uxd D ℓ t u g jS width) Z₀ (aLE D) jS
   ((F false).cost+(R false).cost) ((F true).cost+(R true).cost) bonus:=by
  apply uol.ml6
  have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
   (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
  have kO:=ok.a2o
  obtain ⟨ec,eq,_,_⟩:=u6j a ok hw
  unfold a5T at pay band
  unfold bno at eq
  clear * - pay gd de f l kO ec eq band hw
  have o:4≤20*1048575+9*cost D:=by omega
  rcases band with band|band <;>
   zify [o] at pay gd de f l kO ec eq band hw ⊢ <;>
   linarith only[pay,gd,de,f,l,kO,ec,eq,band,hw]
end ugI
end
end
section
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ jS ℓ bonus:ℕ} {s:pX D}
variable (a:ME D U P S r t u g ix (bdW D ℓ t)) (ok:bdu s r t u ix jS ℓ bonus)
variable {F:Bool→ u9q} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:ezn D U P S r t u g (bdW D ℓ t) F dL y T)
variable (p:eJK D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem fNG (de:δ≤2) {j:K} (hj:j∈U):
  u4P D ℓ r t u g+4*(S j).natDegree≤ T j+J j∧T j+J j≤9160000:=by
  obtain ⟨A,R₀,_,_,h₀,k₀,e₀,_⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,_⟩:=p j hj
  have lo:=ok.ac8.tlo
  have hi:=ok.ac8.thi
  have il:=ok.ac8.ilo
  have b:=(a.base j hj).2.1
  rw[natDegree_mul (a.base j hj).1 a.tn] at h₁
  unfold u4P aLE a5T
  unfold bdW at e₀
  constructor
  ·have lm:=ok.capMass
   have low79:=(u6j a ok (le_refl 3700)).2.2.2
   unfold u4P aLE a5T at low79
   clear * - h₀ h₁ e₀ e₁ lo lm b low79
   omega
  ·clear * - k₀ k₁ h₀ h₁ de hi il b
   omega
include a ok q p in
theorem cU6 (de:δ≤2) {j:K} (hj:j∈U):
  u4P D ℓ r t u g≤ T j+J j∧T j+J j≤9160000:=by
  obtain ⟨lo,hi⟩:=fNG a ok q p de hj
  exact ⟨by omega,hi⟩
include a ok q p in
theorem mfV (de:δ≤2) (many:59000000000≤ U.card):
  ∃ (V:Finset K) (Z₀ width:ℕ),V⊆U∧73000000≤ V.card ∧
   7307142+aLE D+255≤ Z₀+a5T D ℓ r t u g∧Z₀≤12000000 ∧
   width≤3700 ∧ (width≤256∨7307142+aLE D+57600≤Z₀+a5T D ℓ r t u g) ∧
   ∀j∈V,T j+J j≤ Z₀∧Z₀≤ T j+J j+width:=by
  let b:=u4P D ℓ r t u g
  -- The first 225 intervals are narrower. Beyond them the increase in Z₀
  -- cKK for the wider intervals in fzz.
  let k (j:K):=if T j+J j<b+57600 then (T j+J j-b)/256 else 225+(T j+J j-b-57600)/3701
  have n:7063000≤ b:=(u6j a ok (le_refl 3700)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 808:=by
   have ht:=cU6 a ok q p de hj
   rw[Finset.mem_range]
   unfold k
   split<;>omega
  have bins:∃i∈Finset.range 808,73000000<(U.filter (fun j=>k j=i)).card:=by
   by_contra! h
   have c:=Finset.sum_le_sum h
   rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 808) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,c⟩:=bins
  have l:=Finset.mem_range.mp hi
  have low:b≤9160000:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact le_trans (cU6 a ok q p de hj).1 (cU6 a ok q p de hj).2
  have floor:7307142+aLE D≤b+a5T D ℓ r t u g:=by unfold b u4P;omega
  by_cases first:i<225
  ·refine ⟨U.filter (fun j=>k j=i),b+256*i+255,256,Finset.filter_subset _ U,c.le,
      by omega,by omega,by decide,Or.inl le_rfl,?_⟩
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   have s:b≤ T j+J j:=(cU6 a ok q p de hj).1
   unfold k at e
   split at e<;>omega
  refine ⟨U.filter (fun j=>k j=i),b+57600+3701*(i-225)+3700,3700,
    Finset.filter_subset _ U,c.le,by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have low:b≤ T j+J j:=(cU6 a ok q p de hj).1
  unfold k at e
  split at e<;>omega
end
section
include a ok q p in
theorem lst (de:δ≤2) {j:K} (hj:j∈U) (red:(S j).natDegree+jS≤r.natDegree)
  {Z₀ width:ℕ} (hw:width≤3700) (tr:T j+J j≤ Z₀∧Z₀≤ T j+J j+width)
  (plan:Bool):
  dhX (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if plan then uxd D ℓ t u g jS width+Z₀+8*jS-(7232179+2*aLE D)
    else uxd D ℓ t u g jS width) Z₀:=by
  obtain ⟨A,R₀,hm,_,h₀,k₀,e₀,p₀⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1⟩
  have l:=u6j a ok hw
  have redc:jS≤c:=by unfold c;omega
  clear * - tr hm h₀ h₁ e l redc de
  unfold bdW at hm
  unfold bno at l
  have pos:7232179+2*aLE D≤uxd D ℓ t u g jS width+Z₀:=by clear * - l;omega
  cases plan<;>norm_num<;>omega
private def fzx(n:ℕ):ℕ:=
 if n<128000 then n/32 else if n<1024000 then 4000+(n-128000)/256 else 7500+(n-1024000)/2048
private def fza(i:ℕ):ℕ:=if i<4000 then 31 else if i<7500 then 255 else 2047
private def dS3(i:ℕ):ℕ:=
 if i<4000 then 32*i+31 else if i<7500 then 128255+256*(i-4000) else 1026047+2048*(i-7500)
private theorem nvc(i:ℕ)(l:i<8100):
 31≤dS3 i ∧ fza i≤3700 ∧
 (10100*fza i+22*31≤22*dS3 i+10100*31 ∧ dS3 i≤2300000):=by
 unfold dS3 fza;split_ifs<;>omega
private theorem nvS(i n:ℕ)(h:i≤fzx n):dS3 i≤n+fza i:=by
 unfold fzx at h;unfold dS3 fza;split_ifs at *<;>omega
private theorem nvR(i n:ℕ)(h:fzx n=i):n≤dS3 i:=by
 unfold fzx at h;unfold dS3;split_ifs at *<;>omega
include a ok q p in
theorem mfX (de:δ≤2) (many:59000000000≤ U.card):
  ∃ (V V₀:Finset K) (Z₀ width:ℕ),V⊆U∧73000000≤ V.card ∧
   U.card≤V.card+1200000 ∧ V₀⊆V ∧ 140≤V₀.card ∧
   7307142+aLE D+31+4*(r.natDegree-jS)≤ Z₀+a5T D ℓ r t u g∧Z₀≤12000000 ∧
   width≤3700 ∧
   10100*width+22*(7307142+aLE D+31)≤22*(Z₀+a5T D ℓ r t u g)+10100*31 ∧
   ∀j∈V,(j∈V₀→T j+J j≤ Z₀)∧Z₀≤ T j+J j+4*(r.natDegree-(S j).natDegree-jS)+width ∧ T j+J j≤12000000:=by
  let b:=u4P D ℓ r t u g+4*(r.natDegree-jS)
  let value (j:K):=T j+J j+4*(r.natDegree-(S j).natDegree-jS)
  have aoM (j:K) (hj:j∈U):b≤value j∧value j≤9206600:=by
   have h:=fNG a ok q p de hj
   have hb:=ok.ac8.blo
   unfold b value
   omega
  let k (j:K):=fzx (value j-b)
  have n:7063000≤ b:=le_trans (u6j a ok (le_refl 3700)).2.2.2 (Nat.le_add_right _ _)
  have ex (j:K) (hj:j∈U):k j∈Finset.range 8100:=by
   have ht:=aoM j hj
   rw[Finset.mem_range]
   unfold k fzx
   split_ifs<;>omega
  let bucket (i:ℕ):=U.filter (fun j=>k j=i)
  let EV:=(Finset.range 8100).filter fun i=>140≤(bucket i).card
  have hit:EV.Nonempty:=by
   by_contra no
   have h:∀i∈Finset.range 8100,(U.filter (fun j=>k j=i)).card≤139:=by
    intro i hi
    by_contra! hh
    exact no ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
   have c:=Finset.sum_le_sum h
   rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 8100) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,hmin⟩:=Finset.exists_min_image EV id hit
  obtain ⟨hi,c⟩:=Finset.mem_filter.mp hi
  have l:=Finset.mem_range.mp hi
  let V:=U.filter (fun j=>i≤k j)
  have low:U.card≤V.card+1200000:=by
   have h:∀m∈Finset.range i,(U.filter (fun j=>k j=m)).card≤139:=by
    intro m hm
    replace hm:=Finset.mem_range.mp hm
    by_contra! hm'
    exact hm.not_ge (hmin m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm'⟩))
   have inc:U\V⊆(Finset.range i).biUnion bucket:=by
    intro j hj
    obtain ⟨ju,jv⟩:=Finset.mem_sdiff.mp hj
    have lt:k j< i:=lt_of_not_ge (fun e=>jv (Finset.mem_filter.mpr ⟨ju,e⟩))
    exact Finset.mem_biUnion.mpr ⟨k j,Finset.mem_range.mpr lt,Finset.mem_filter.mpr ⟨ju,rfl⟩⟩
   have sum:=Finset.sum_le_sum h
   rw[Finset.sum_const,Finset.card_range,smul_eq_mul] at sum
   have card:=(Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans sum)
   have:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
   omega
  have first:bucket i⊆V:=by
   intro j hj
   obtain ⟨ju,e⟩:=Finset.mem_filter.mp hj
   exact Finset.mem_filter.mpr ⟨ju,e.ge⟩
  have bu:b≤9206600:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact le_trans (aoM j hj).1 (aoM j hj).2
  have floor:7307142+aLE D+4*(r.natDegree-jS)≤b+a5T D ℓ r t u g:=by unfold b u4P;omega
  obtain ⟨pr,pa,pb⟩:=nvc i l
  have ib:4*(r.natDegree-jS)≤46600:=by have:=ok.ac8.blo;omega
  refine ⟨V,bucket i,b+dS3 i,fza i,Finset.filter_subset _ _,by omega,low,first,c,
      by omega,by omega,pa,by omega,?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  obtain ⟨s,h⟩:=aoM j hj
  have le:=nvS i (value j-b) e
  unfold value at s h le
  refine ⟨?_,by omega,by omega⟩
  intro hj'
  have eq:=(Finset.mem_filter.mp hj').2
  have lt:=nvR i (value j-b) eq
  unfold value at lt
  omega
include a ok q p in
theorem upo (de:δ≤2) {j:K} (hj:j∈U) (red:(S j).natDegree+jS≤r.natDegree)
  (axe:5*1478981+8*(jS+bonus)+8*(S j).natDegree≤
    5*((uff D (P j) (S j*t) t).card+bdW D ℓ t)+8*r.natDegree)
  {Z₀ width T':ℕ} (hw:width≤3700) (tr:T j+J j≤ T'∧Z₀≤ T j+J j+4*(r.natDegree-(S j).natDegree-jS)+width)
  (plan:Bool):
  dhY (jS+bonus) (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if plan then uxd D ℓ t u g jS width+Z₀+8*jS-(7232179+2*aLE D)
    else uxd D ℓ t u g jS width) T':=by
  obtain ⟨A,R₀,hm,hm73,h₀,k₀,e₀,p₀⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1,?_⟩
  all_goals
   have l:=u6j a ok hw
   have redc:jS≤c:=by unfold c;omega
   have aCV:c+(S j).natDegree=r.natDegree:=by unfold c;omega
   clear * - tr hm h₀ h₁ e l redc de axe aCV hm73
   unfold bdW at hm axe
   unfold bno at l
   have pos:7232179+2*aLE D≤uxd D ℓ t u g jS width+Z₀:=by clear * - l;omega
   cases plan<;>norm_num<;>omega
end
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
section
include N NL in
theorem mjL {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:aly u g B)
  (U:Finset K) (sub:U⊆u.V) (many:59000000000≤ U.card)
  (inj:Set.InjOn u.abB ↑U)
  (A E':K→ K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y*v.t))
  (M G:K[X])
  (ct:adH (x.d u.z u.hz.mem).D)
  (s:pX (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  (a:ME (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
    (uez.SK v u.z) (bdW (x.d u.z u.hz.mem).D ℓ v.t))
  (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.ResY)
  (jS:ℕ) (red:∀y∈U,(E' y).natDegree+jS≤(p.r u.z).natDegree)
  (axe:let D:=(x.d u.z u.hz.mem).D
       ∀y∈U,5*1478981+8*(jS+bonus)+8*(E' y).natDegree≤
        5*((uff D (A y) (E' y*v.t) v.t).card+bdW D ℓ v.t)+8*(p.r u.z).natDegree)
  (ok:bdu s (p.r u.z) v.t M (uez.SK v u.z) jS ℓ bonus):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.abB∧73000000≤ V.card ∧ U.card≤V.card+1200000 ∧
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  intro D
  have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.abB y:=
   (u.u93 (sub hy) (divs y hy)).1
  have dy (y:K) (hy:y∈U):E(u.abB y) D.f0=E(u.abB y) D.f1*d.d1 (u.abB y):=
   u.cx1 N x (sub hy)
  have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
  obtain ⟨F,T,c₀,f⟩:=hJ8 NL N a ct s k clean u.abB eq dy
  obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=gzo NL N a ok.Ov ct ne u.abB eq dy
  obtain ⟨W,W₀,Z₀,width,sw,nw,almost,ss,small,tr,zmax,hw,band,pay⟩:=mfX a ok f top de many
  have m:(W.image u.abB).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
  have b:=ok.ac8.blo
  obtain ⟨e₀,e₁,dl,_⟩:=u6j a ok hw
  have tax:=fzz a ok (Z₀:=Z₀) (by clear * - tr hw band;omega) (.inl band) hw de c₀ c₁
  have time:7232179+2*aLE D+(bno D ℓ v.t M G+width)≤Z₀+257600:=by
   have gd:=natDegree_le_of_dvd a.gt a.tn
   have tm:=And.intro ok.capMass ok.time
   dsimp only[D]
   clear * - tm tr e₀ gd hw band
   unfold bno
   unfold a5T at tr band
   omega
  have n₀:140≤(W₀.image u.abB).card:=by
    rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑U from ss.trans sw))]
    exact small
  let bill71 (y:K):=max Z₀ (T y+J y)
  have d₀:=fun (y:K) (hy:y∈W)=>upo a ok f top de (sw hy) (red y (sw hy)) (axe y (sw hy)) hw
    (show T y+J y≤bill71 y∧Z₀≤T y+J y+4*((p.r u.z).natDegree-(E' y).natDegree-jS)+width from ⟨le_max_right _ _,(pay y hy).2.1⟩)
  have smallBill71 (y:K) (hy:y∈W) (hy':y∈W₀):bill71 y=Z₀:=max_eq_left ((pay y hy).1 hy')
  have topBill71 (y:K) (hy:y∈W):bill71 y≤12000000:=max_le zmax (pay y hy).2.2
  obtain ⟨V,sv,nv,result⟩:=u.mKV N NL (jS:=jS) x ch W (sw.trans sub)
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) W₀ ss n₀ A (fun j=>E' j*v.t) (fun y hy=>divs y (sw hy))
   (fun y hy=>by
    have small:=red y (sw hy)
    have prod:=natDegree_mul_le (p:=E' y) (q:=v.t)
    omega)
   δ (by omega) h' f' view (b.trans (le_trans (show 11650≤1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
   (aLE D) (uxd D ℓ v.t M G jS width) Z₀ (bno D ℓ v.t M G+width)
   ok.ac8 e₀ ((Nat.le_add_right _ (6*jS)).trans_eq e₁.symm) dl time zmax (by
     have gd:=natDegree_le_of_dvd a.gt a.tn
     have tm:=And.intro ok.capMass ok.time
     try dsimp only[D]
     clear * - gd tm tr e₀ de
     unfold a5T at tr
     omega) tax
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [Bool.false_eq_true,ite_false] using d₀ y hy false⟩)
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [ite_true] using d₀ y hy true⟩)
  have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
  exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,by omega,result⟩
end
section
end
end HE.Iu.NO.Equiv
section
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
section
def DJ (i:I):L:=ι (BinaryIRSProfile.domain i)
def fSW (D:kA) (A B:L[X]):=
  Finset.univ.filter (fun i:I=>A.eval (DJ i)=ι (D.y i)*B.eval (DJ i))
def cvA (D:kA) (T:K[X]) (A B:L[X]) (ℓ:ℕ:=D.n0):Prop:=
  1476421≤(fSW D A B \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D T
theorem cug:Function.Injective DJ:=fun _ _ h=>
  BinaryIRSProfile.domain.injective ((ι).injective h)
theorem shrink {ℓ:ℕ} {p q A B c T:K[X]} (D:kA)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q jF)
  (many:1476421≤(uff D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D T):
  cvA D T (A.map ι) (B.map ι) ℓ:=by
  have sub:uff D p (q*T) T⊆fSW D (A.map ι) (B.map ι):=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (usH unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   apply Finset.mem_filter.mpr
   refine ⟨m,?_⟩
   rw[DJ,eval_map_apply,eval_map_apply,←map_mul]
   exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
  unfold cvA
  refine le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card ?_) _) _)
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
end
section
include N NL in
theorem eyP {h f A g:BiPoly K} {y:RatK} {p q:K[X]}
  (qn:q≠0) (eq:φ p=φ q*y)
  (dy:E(y) f=E(y) h*d.d1 y)
  (ok:E(y) g≠0∧E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
  let r:=ψ (μ p)/ψ (μ q)
  r=awl K L y ∧
  V(r) (g.map μ)≠0 ∧
  V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r ∧
  V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
  intro r
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
  have e:r=awl K L y:=by
   unfold r
   rw[←unS,←unS,←map_div₀,eq,mul_div_cancel_left₀ _ n]
  obtain ⟨e₁,e₂⟩:=cK7 N NL y
  rw[e,←urU,←urU,←urU,←urU,←e₁,←e₂,ok.2,dy]
  simp only[map_mul,map_pow]
  exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
end
end ugi
end
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
theorem jRU {ℓ:ℕ} {U:Finset K} {M:K[X]}
  (pr:ugW D U u.ac3 p.r (p.r u.z) v.t M
     (uez.SK v u.z) (2560+D.n0+Df D v.t))
  (avK:∀y∈U,1476421≤(uff D (u.ac3 y) (p.r y*v.t) v.t \
      (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D v.t)
  (sub:U⊆u.V) {y:K} (hy:y∈U) (limit:ℕ)
  (jS:limit≤(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree):
  ∃A B:K[X],IsCoprime A B∧B≠0∧φ A=φ B*u.abB y ∧
    A.natDegree≤1048575+uez.SK v u.z+B.natDegree ∧
    B.natDegree+limit≤(p.r u.z).natDegree+v.t.natDegree ∧
    cvA D v.t (A.map ι) (B.map ι) ℓ ∧
    ∃c:K[X],IsCoprime (p.r u.z) c∧u.ac3 y=c*A∧p.r y*v.t=c*B:=by
  obtain ⟨A,B,c,pa,qb,cp⟩:=Ns.cLq (u.ac3 y) (u.denom y) (u.dn (sub hy))
  have n:=u.dn (sub hy)
  rw[qb] at n
  have r:=pr.base y hy
  have k:IsCoprime (p.r u.z) c:=
   (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
  obtain ⟨eq,bn,ad⟩:=u.u93 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
  refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (avK y hy),c,k,pa,qb⟩
  have b:=u.u2I (sub hy)
  rw[qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
  let h:=EuclideanDomain.gcd (p.r y) (u.ac3 y)
  have ha:h∣c*A:=by rw[←pa];exact EuclideanDomain.gcd_dvd_right _ _
  have hb:h∣c*B:=by rw[←qb,denom];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
  have hc:h∣c:=by
   obtain ⟨a,b,eq⟩:=cp
   have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
   rwa [show a*(c*A)+b*(c*B)=c*(a*A+b*B) by ring,eq,mul_one] at k
  have lim:=jS.trans (natDegree_le_of_dvd hc (left_ne_zero_of_mul n))
  omega
end
end HE.Iu.NO.Equiv
section
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
def target (D:kA):L→ L:=Function.extend DJ (fun i=>ι (D.y i)) (fun _=>0)
theorem target_eq (D:kA) (i:I):target D (DJ i)=ι (D.y i):=cug.extend_apply _ _ _
end ugi
end
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxPushSignal51

section UnitBlockDarbouxVertFiber51
section
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open ubi Ew
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open anM
variable {h f A B g p:L[X][X]}
section
theorem mgv (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
  (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
  ∃t:L[X],t≠0∧∃m l:L[X][X],C t=quartic a b c*m+KN (quartic a b c)*l:=by
  have e (x y s:L[X]) (a:s^2=(x*y).derivative):
    (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
   rw[←map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
  have p':=e a c u p
  have q':=e a b v q
  have r':=e b c z r
  let T:L[X][X]:=C u^2-C v^2*X^2
  refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw[CharTwo.sub_eq_add];exact n),
   C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
  rw[ctP,map_mul,map_add,map_sub,map_pow,map_mul]
  rw[show (C u^2+C v*C z)*(C u^2-C v*C z)=
    (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
  unfold T quartic
  rw[p',q',r']
  ring
end
section
theorem mho (a b c:L[X]):
  hasseDeriv 2 (quartic a b c)=C b:=by
  rw[quartic,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
    hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
    CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
    Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
section
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
def aC2:Finset L:=Finset.univ.image DJ
theorem b1j {W:Finset L} (inc:aC2⊆W) (a:Option L→ℝ)
  (an:a none=0) (off:∀x,(¬∃i,DJ i=x)→ a (some x)=0):
  ∑x∈MA W,a x=∑i,a (some (DJ i)):=by
  rw[MA,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
  have e:∑x∈aC2,a (some x)=∑x∈W,a (some x):=by
   apply Finset.sum_subset inc
   intro x _ no
   apply off
   rintro ⟨i,rfl⟩
   exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw[←e,aC2,Finset.sum_image cug.injOn]
end
section
def a6p (D:kA) (i:I):ℕ:=if 2≤ D.k i then 1 else 0
def marks (D:kA):L→ℕ:=Function.extend DJ (a6p D) (fun _=>0)
def bdc (D:kA) (T:K[X]) (i:I):ℕ:=
 if 2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def arA (D:kA) (T:K[X]):L→ℕ:=
 Function.extend DJ (bdc D T) (fun _=>0)
theorem u0n (D:kA) (T:K[X]) (i:I):
  arA D T (DJ i)=bdc D T i:=cug.extend_apply _ _ _
theorem u7v (D:kA) (T:K[X]) {x:L} (no:¬∃i,DJ i=x):
  arA D T x=0:=Function.extend_apply' _ _ _ no
theorem a8Y (D:kA) (i:I):marks D (DJ i)=a6p D i:=cug.extend_apply _ _ _
theorem bOJ (D:kA) {x:L} (no:¬∃i,DJ i=x):marks D x=0:=
  Function.extend_apply' _ _ _ no
end
section
def token (D:kA):Option L→ℕ
 | none=>0
 | some x=>marks D x
theorem dz6 (D:kA) (x:Option L):token D x≤1:=by
  cases x with
  | none=>exact Nat.zero_le _
  | some x=>
   rw[token]
   by_cases c:∃i,DJ i=x
   ·obtain ⟨i,rfl⟩:=c
    rw[a8Y,a6p]
    split<;> omega
   rw[bOJ D c];omega
end
end ugi
end
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
section
end
end HE.Iu.NO.Equiv
section
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
section
variable {s:pX D}
theorem jlW (t:DF s):t.p^2+t.q*t.r≠0:=by
  rw[t.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s) (pow_ne_zero _ (Ox _)))
   (pow_ne_zero _ (Ox _))) t.cn
theorem i80 (t:DF s):
  ∃v:K[X],v≠0∧∃m l:BiPoly K,C v=D.f1*m+KN D.f1*l:=by
  rw[u7q]
  exact mgv _ _ _ _ _ _ t.p2 t.q2 t.r2 (jlW t)
theorem f9Y (t:DF s):∃b:K[X],b≠0∧hasseDeriv 2 D.f1=C b:=by
  refine ⟨D.gj 1,?_,by rw[u7q,mho]⟩
  intro z
  apply pow_ne_zero 2 t.qn
  rw[t.q2,z,mul_zero,derivative_zero]
theorem gaa (t:DF s) (ct:adH D)
  {V:Finset RatK} {A a:BiPoly K} {e:ℕ}
  (j:aCE d D.f1 D.f0 A a 1300 V) (bd:A.natDegree≤ e):
  resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  have fd:(D.f0.map μ).natDegree≤5:=ct.fc
  have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
  rw[natDegree_map_eq_of_injective mi] at hd fd
  rw[resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
  exact iWy j.LS j.rel (i80 t) (f9Y t) hd fd rn bd
end
section
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
structure ah3 (D:kA) (T:K[X]) (ix b:ℕ) (dL:Om (FractionRing L[X]))
  (a A:BiPoly L) where
  KT:Finset K
  n:70000000≤ KT.card
  P:(↥KT)→ L[X]
  Q:(↥KT)→ L[X]
  tier:c4w (1048575+ix) (cost D) a A
  frame:Push.Frame (1048575+ix) tier.G (4*(1048575+ix)+cost D) tier.J tier.e
   a (D.f1.map μ) A P Q
  qd:∀i,(Q i).natDegree≤ b+T.natDegree
  eq:∀i,let y:=ψ (P i)/ψ (Q i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
  aJH:∀i,cvA D T (P i) (Q i)
  clean:∀i,bNw (D.f1.map μ) a (μ T) (Q i)
  tn:T≠0
  ct:adH D
  cap:∀i,D.k i≤3
  square77:tier.e=14→∃Q:L[X],A.coeff 14=Q^2
end
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def W:Finset L:=aC2 ∪ (μ (D.gj 2)).roots.toFinset ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
  Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:aC2⊆t.W:=by intro x h;simp[W,h]
theorem lZX:(μ (D.gj 2)).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ih (i:↥t.KT):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
  intro x h
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
include NL in
theorem raw (x:Option L) (i:↥t.KT):
  X^(3*agb W₀ H₀ 4 h₀ t.P t.Q x i+2*ald W₀ t.tier.G a x) ∣
  X^(2*api (μ T) x)*Push.form (RG W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x i) (dn t.Q x i):=by
  have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
  have r:=t.frame.sheet.ito NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
   t.tier.low t.frame.hc t.tier.ge t.frame.fn x i
  rw[t.frame.var_eq] at r
  exact r
include NL in
theorem hXP (he:t.tier.e=14) (x:Option L) (i:↥t.KT):
  X^(3*agb W₀ H₀ 4 h₀ t.P t.Q x i+2*ald W₀ t.tier.G a x) ∣
  X^(api (μ T) x)*Push.form (RG W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x i) (dn t.Q x i):=by
  have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
  have r:=t.frame.sheet.imz NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
   (show 14≤t.tier.e by omega) t.frame.hc t.tier.ge t.frame.fn x i
  rw[t.frame.var_eq] at r
  exact r

end
section
theorem iDJ {ι':Type} [Fintype ι'] (k:ι'→ℕ)
  (n:Fintype.card ι'=2097152):
  let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
  let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
  ∑i:ι',(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=2097152-a-b:=by
  intro a b
  have e (i:ι'):(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=(1:ℝ)-(if k i=0 then (1:ℝ) else 0)-
     (if k i=1 then (1:ℝ) else 0):=by
   split_ifs<;> norm_num<;> omega
  simp_rw[e]
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
  change (↑(2097152:ℕ):ℝ)*1-a*1-b*1=_
  rw[show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
  ring
theorem dx8:(∑x∈MA t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
  rw[b1j t.inc _ (by rw[token,Nat.cast_zero]) (fun x n=>by simp[token,bOJ D n])]
  simp_rw[token,a8Y]
  unfold n0 n1
  exact iDJ D.k BinaryIRSProfile.card_index
theorem cVV:(∑x∈MA t.W,(ald W₀ t.tier.G a x:ℝ))=(t.tier.G:ℝ):=
  t.frame.cVV t.W t.ig
theorem gbW:(∑x∈MA t.W,∑i,(agb W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=aPq H₀ 4 t.Q:=
  t.frame.btC.dH7 t.W t.ih
theorem dz7:(∑x∈MA t.W,(aSx W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)) ≤
  (t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ):=
  t.frame.dz7 t.W
theorem gbX:(∑i,((t.Q i).natDegree:ℝ))≤
   (Fintype.card (↥t.KT):ℝ)*((b:ℝ)+T.natDegree):=by
  have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
  rw[Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
  exact_mod_cast e
end
end ah3
end
end ugi
end
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial NQ Ew ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem iBD (hd:h.natDegree≤4) (fd:f.natDegree≤5)
  (x:L) (qn:Q.eval x≠0) (hy:h.map (evalRingHom x)=0)
  (eq:V(φ P/φ Q) f=V(φ P/φ Q) h*d.d1 (φ P/φ Q)):
  (f.map (evalRingHom x)).eval (P.eval x/Q.eval x)=0:=by
  have hn:Q≠0:=by intro z;rw[z,eval_zero] at qn;contradiction
  have fqn:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
  have ye:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ fqn
  have r:form f 5 P Q*Q+form h 4 P Q*hasseDeriv 1 Q*P=
   form h 4 P Q*Q*hasseDeriv 1 P:=by
   apply IsFractionRing.injective L[X] E
   have der:=congrArg d.d1 ye
   rw[d.m1,N.map1,N.map1] at der
   simp only[map_add,map_mul,aUW h 4 hd hn ye,aUW f 5 fd hn ye,eq]
   linear_combination (φ Q^5*V(φ P/φ Q) h)*der-(φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
  have hn':evalRingHom x (form h 4 P Q)=0:=by
   rw[aGb,hy];simp[form]
  have d₀:=congrArg (evalRingHom x) r
  rw[map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at d₀
  rw[aGb,a5s _ _ _ _ (show evalRingHom x Q≠0 from qn)
     (natDegree_map_le.trans fd)] at d₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_right qn)).resolve_left (pow_ne_zero _ qn)
omit [CharP L 2] in
theorem ehX (x:L) (p:BiPoly L):
  (p.map (Xd x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,coe_evalRingHom]
  exact (show (taylor x (p.coeff i)).eval 0= _ by rw[←coeff_zero_eq_eval_zero,taylor_coeff_zero])
theorem triple (x α:L) (p:BiPoly L) (a:Oi (tU x α p) 3):
  (X-C α)^3∣p.map (evalRingHom x):=by
  have e:taylor α (p.map (evalRingHom x))=(tU x α p).map (evalRingHom 0):=by
   rw[tU,bGf,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
     ehX,taylor_apply,add_comm]
  rw[←uqU,e]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  exact a 0 i (by omega)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
end
end UnitBlockDarbouxVertFiber51

section UnitBlockDarbouxVertEarth51
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:pX D} {t:K[X]}
open Ew.Ns ubr.HE.Iu.NO.uez
attribute [local irreducible] uhK
open DF.acG.acd.afC
theorem l6G (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D t) (LS:aDZ D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+10*D.n3+(off s).card+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=epA f fc tp LS ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=dxE r cp
 have q:=dxE t (ctE tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (aAh D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (bsk f)
 let o:=off s \ aAh D
 have nco:loc o∣loc (ugY D):=
  HE.Iu.ccS s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1⟩)
 have no:loc o∣f.E:=by
  refine dvd_trans ?_ (u1a.bPO f)
  rw[←pow_one (loc o)]
  apply umV
  intro i hi
  rw[pow_one]
  exact atn i _ (Finset.mem_sdiff.mp hi).1
 have np:IsCoprime (loc (aAh D)) (loc o):=by
  apply u1a.iFg
  intro i hi
  unfold loc
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e=>(Finset.mem_sdiff.mp hi).2
   ((BinaryIRSProfile.domain.injective e).symm ▸ hj))
 have p':=cp.of_isCoprime_of_dvd_right nco
 have q':=(ctE tp).of_isCoprime_of_dvd_right nco
 have r4:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc o):=
  (p'.pow_left.mul_left (p'.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q'.pow_left.mul_left (q'.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q'.of_isCoprime_of_dvd_left at').pow_left)
 have div2:=(r4.mul_left np.pow_left).mul_dvd div (dvd_mul_of_dvd_left no _)
 have kO:=natDegree_le_of_dvd div2 (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (Ox A))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (Ox _))) (Ox _),ada,
   natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (Ox _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (Ox A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,ada,ada] at kO
 have pe:(aAh D).card=D.n3:=by unfold aAh n3;congr 1
 rw[pe,ae] at kO
 have many:(off s).card≤ o.card+(aAh D).card:=Finset.card_le_card_sdiff_add_card
 rw[pe] at many
 unfold h at kO
 omega
theorem hBr (f:DF s) (fc:f.C0.derivative=0) (tp:uh7 D t) (LS:aDZ D t) (ct:Ew.adH D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (aDS D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:uj3 D ix) (M:uro D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*uhK D ix+10*D.n3+(off s).card+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=l6G f fc tp LS ct nodes rn un ur rt cp d
 have b:=hQh f H M
 omega
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial NQ Ew ubi Gj Od Od.SV
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Om (FractionRing L[X])} (N:Ra (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem liJ (p q:BiPoly L) (hp:Oi q 5)
  (hu:Oi (aim p q) 7):Oi p 3:=by
  intro i j ij
  have e:=hu (i+1) j (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
  rcases j with _|k
  ·simpa only [coeff_X_mul_zero,coeff_zero,add_zero] using e
  rw[coeff_X_mul,hp _ _ (by omega),add_zero] at e
  exact e
theorem iNm (x:L) (p q:BiPoly L) (r:ℕ) (u:BiPoly L)
  (eq:p.map (Xd x)=C (X^(r+1))*u)
  (odd:∀j:ℕ,p.coeff (2*j+1)=0)
  (d:∀j:ℕ,q.coeff (2*j+1)=(p.coeff (2*j)).derivative):
  (q.map (evalRingHom x)).derivative=(if r=0 then u.map (evalRingHom 0) else 0):=by
  apply Polynomial.ext
  intro j
  rw[coeff_derivative,coeff_map]
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  ·rw[←two_mul] at e
   subst j
   rw[d,coe_evalRingHom,Nat.cast_mul,Nat.cast_two,
    CharTwo.two_eq_zero (R:=L),zero_mul,zero_add,mul_one]
   have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k)) eq
   simp only[coeff_map,coeff_C_mul] at h
   change taylor x (p.coeff (2*k))= _ at h
   rw[←taylor_coeff_zero,taylor_derivative,h,coeff_derivative]
   simp only[zero_add,Nat.cast_zero,mul_one]
   split
   ·rename_i r0
    rw[r0,pow_one,coeff_X_mul,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]
   rename_i ne
   rw[coeff_zero]
   exact X_pow_dvd_iff.mp (dvd_mul_right (X^(r+1)) (u.coeff (2*k))) 1 (by omega)
  ·subst j
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,CharTwo.two_eq_zero,
    zero_mul,zero_add,show (1:L)+1=0 from CharTwo.add_self_eq_zero _,mul_zero]
   split
   ·have h:=congrArg (fun z:BiPoly L=>z.coeff (2*k+1)) eq
    simp only[coeff_map,coeff_C_mul,odd,map_zero] at h
    have t:u.coeff (2*k+1)=0:=(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    rw[coeff_map,t,map_zero]
   rw[coeff_zero]
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem iMX (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j) {r:ℕ} {u:BiPoly L}
  (hfac:RG W₀ H₀ h₀ (some (DJ j))=C (X^(r+1))*u):
  ∃f₀:L[X],f₀≠0∧f₀.natDegree≤5∧(X-C (ι (D.y j)))^3∣f₀ ∧
   (r=0→ f₀.derivative=u.map (evalRingHom 0))∧(r≠0→ f₀.derivative=0) ∧
   ∃y:↥t.KT→ L,∀i,
    (up W₀ t.P t.Q (some (DJ j)) i).eval 0=y i*(dn t.Q (some (DJ j)) i).eval 0 ∧
    (dn t.Q (some (DJ j)) i).eval 0≠0∧f₀.eval (y i)=0:=by
  let f:=D.f0.map μ
  let x:=DJ j
  let α:=ι (D.y j)
  have hp:(h₀).map (Xd x)=C (X^(r+1))*u:=hfac
  have hy:(h₀).map (evalRingHom x)=0:=by
   rw[←ehX,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow (Nat.succ_ne_zero r),C_0,zero_mul]
  have flat (p:BiPoly L):residue (tU x 0 p)=p.map (evalRingHom x):=by
   rw[tU,bGf,C_0,C_0,zero_add,comp_X]
   exact ehX x p
  have e:f.map (evalRingHom x)≠0:=by
   have m:=t.ct.prim x
   rw[flat,flat] at m
   exact m.resolve_right (not_not.mpr hy)
  have b:Oi (tU x α f) 3:=by
   by_cases k:D.k j=2
   ·exact (t.ct.two j k).2.1
   have l:=t.cap j
   have z:=t.ct.three j (by omega)
   exact liJ _ _ z.1 z.2.2
  have l:=iNm x h₀ f r u hp (fun z=>(ug1.native D z).2.2)
    (fun z=>(ug1.native D z).1)
  refine ⟨_,e,natDegree_map_le.trans t.ct.fc,triple x α f b,
    fun y=>by rw[l,if_pos y],fun y=>by rw[l,if_neg y],?_⟩
  have tc:(μ T).eval x≠0:=by
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
  have nh:((h₀).coeff 4).eval x=0:=by
   have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
   simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
  refine ⟨fun i=>(t.P i).eval x/(t.Q i).eval x,fun i=>?_⟩
  have qn:(t.Q i).eval x≠0:=by
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval x≠0:=(cal cp x).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   exact left_ne_zero_of_mul bz
  have z (P:L[X]):eval 0 (uni 0 P (some x))=P.eval x:=by
   change eval 0 (taylor x P)=_
   rw[←coeff_zero_eq_eval_zero,taylor_coeff_zero]
  refine ⟨(z (t.P i)).trans ?_,(z _).symm ▸ qn,iBD NL t.ct.hc.le t.ct.fc x qn hy (t.eq i).1⟩
  change (t.P i).eval x=_*eval 0 (uni 0 (t.Q i) (some x))
  rw[z,div_mul_cancel₀ _ qn]
end ah3
noncomputable section
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
theorem ein:
  let p:=anH t.P t.Q (target D) (arA D T)
  (∑x∈MA t.W,∑i,∑j,aWY W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)≤
  3*aPq H₀ 4 t.Q+2*(Fintype.card (↥t.KT):ℝ)*t.tier.G+
    2*aHA t.W p+(Fintype.card (↥t.KT):ℝ)*(2097152-(D.n0:ℝ)-D.n1)+bn3 W₀ t.Q:=by
  intro p
  have e:=t.frame.ein t.W t.ig t.ih p (token D)
  rwa [t.dx8] at e
end ah3
end
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def aQS (j:I):K[X]→+* L[X]:=(Xd (DJ j)).comp μ
theorem uxO (j:I) (m:ℕ) (u:K[X]):
  X^m∣aQS j u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[uqU,←Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem u5q (j:I):
  RG W₀ H₀ h₀ (some (DJ j))=
    C (aQS j (D.gj 2))*X^4+C (aQS j (D.gj 1))*X^2+C (aQS j (D.gj 0)):=by
  rw[Push.RG,ugW.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,aQS,
   RingHom.comp_apply]
theorem dsF (j:I):
  (Push.RG W₀ H₀ h₀ (some (DJ j))).eval (C (ι (D.y j)))=
  aQS j (D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):=by
  have e:aQS j (C (D.y j))=C (ι (D.y j)):=by
   change taylor _ ((C (D.y j)).map ι)=_
   rw[map_C,taylor_C]
  rw[u5q]
  simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,_root_.map_add,_root_.map_mul,_root_.map_pow,e]
theorem b95 (j:I) {d:ℕ} {u:BiPoly L}
  (fac:Push.RG W₀ H₀ h₀ (some (DJ j))=C (X^d)*u):
  ∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k:=by
  intro k
  rw[←uxO]
  have div(k:ℕ):X^d∣(Push.RG W₀ H₀ h₀ (some (DJ j))).coeff k:=by
   rw[fac,coeff_C_mul];exact dvd_mul_right _ _
  have c:=div (2*k.val)
  rw[u5q] at c
  fin_cases k<;>simpa [coeff_C_mul,coeff_X_pow,coeff_C] using c
theorem fxW (j:I) (kj:2≤ D.k j):
  X∣aQS j (D.gj 1)∧X∣(Push.RG W₀ H₀ h₀ (some (DJ j))).eval (C (ι (D.y j))):=by
  rw[dsF,←pow_one (X:L[X]),uxO,uxO]
  exact ⟨(pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
      (ujA.ul2 (D:=D) j),
     (pow_dvd_pow _ (by omega:1≤2*D.k j-1)).trans (blJ D j)⟩
theorem dsY (j:I):
  (X^2∣aQS j (D.gj 1)∧X^4∣(Push.RG W₀ H₀ h₀ (some (DJ j))).eval
   (C (ι (D.y j))))↔utl D j:=by
  rw[dsF,uxO,uxO]
  rfl
theorem f9q (j:I) (kj:2≤ D.k j) (i:↥t.KT):
  anH t.P t.Q (target D) (arA D T) (some (DJ j)) i =
  if (t.P i).eval (DJ j)=ι (D.y j)*(t.Q i).eval (DJ j) then 1 else 0:=by
 rw[anH,target_eq,u0n,bdc,if_pos (Or.inl kj)]
end
section
include NL in
theorem dsb (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j):
  let x:=some (DJ j)
  aNz (Push.RG W₀ H₀ h₀ x) (Push.RG W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x) (dn t.Q x)
   (agb W₀ H₀ 4 h₀ t.P t.Q x)
   (anH t.P t.Q (target D) (arA D T) x) (ι (D.y j)) (ald W₀ t.tier.G a x):=by
  intro x
  apply t.frame.hFc _ _ _ t.tier.low (t.f9q j kj)
  intro i
  have b:=t.raw NL x i
  have tp:api (μ T) x=0:=by
   apply rootMultiplicity_eq_zero
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
  rw[tp,mul_zero,pow_zero,one_mul] at b
  exact b
include NL in
theorem fxI (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j) {d:ℕ} {u:BiPoly L}
  (fac:Push.RG W₀ H₀ h₀ (some (DJ j))=C (X^d)*u) (lo:0< d):
  let x:=some (DJ j)
  Nonempty (bIo (up W₀ t.P t.Q x) (dn t.Q x)
   (anH t.P t.Q (target D) (arA D T) x) u (ι (D.y j)) d):=by
  intro x
  obtain ⟨r,er⟩:=Nat.exists_eq_succ_of_ne_zero lo.ne'
  subst d
  obtain ⟨f₀,fn,fd,fc,fr,fl,y,yp⟩:=t.iMX NL clear j kj fac
  refine ⟨⟨y,f₀,fn,fd,fc,(fun c=>fr (by omega)),(fun c=>fl (by omega)),yp,?_⟩⟩
  intro i
  simpa only [x,up,dn,uni,taylor_eval,zero_add] using t.f9q j kj i
end
end ah3
end ugi
end
end ubr
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
noncomputable section
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end ah3
end
end ugi
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end ah3
section
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
theorem f3e (ct:adH D)
  (div:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ none)
  (i:Fin 3) (z:D.gj i≠0):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
  have n:(h₀).coeff (2*i.val)≠0:=by
   rw[coeff_map,ukh]
   exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr z
  have l:=(fnp ct ix).2.2.1 (2*i.val) n
  change ((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀≤ H₀ at l
  have hc:=((C_dvd_iff_dvd_coeff _ _).mp div) (2*i.val)
  rw[bdf] at hc
  let d:ℕ:=H₀-2*i.val*W₀
  have a:((h₀).coeff (2*i.val)).natDegree≤ d:=Nat.le_sub_of_add_le l
  have v:c≤ rootMultiplicity 0 (uni d ((h₀).coeff (2*i.val)) none):=by
   rw[le_rootMultiplicity_iff (ay3 n d none),C_0,sub_zero];exact hc
  rw[uni,uuo _ _ n a] at v
  have r:((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀+c≤ H₀:=by unfold d at a v;omega
  rwa [coeff_map,ukh,coe_mapRingHom,natDegree_map] at r
theorem cQW (ct:adH D)
  (div:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ none)
  (i:Fin 3):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
  by_cases n:D.gj i=0
  ·have d:=f3e ct div 2 D.GV
   rw[n,natDegree_zero]
   fin_cases i<;>norm_num at d ⊢<;> omega
  exact f3e ct div i n
end
section
open jZ ugW
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
theorem cQE (x:L) (div:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x))
  (i:Fin 3):(X-C x)^c∣μ (D.gj i):=by
  have b:=(C_dvd_iff_dvd_coeff _ _).mp div (2*i.val)
  rw[bdf,uni,coeff_map,ukh] at b
  exact (uqU _ _ _).mp b
theorem dId {x:L} {p q:K[X]} (a:VH x p=0) (h:p∣q):VH x q=0:=by
  obtain ⟨r,rfl⟩:=h
  rw[map_mul,a,zero_mul]
theorem jcl (ct:adH D) (tp:uh7 D T)
  (x:L) (div:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x))
  (z:VH x T=0):c≤ ordK(x,T):=by
  obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.att
  have tn:μ T≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr tp.tn
  have pos:0< ordK(x,T):=(rootMultiplicity_pos tn).mpr z
  by_contra! h
  have l:(X-C x)^2∣μ (D.gj 0):=(pow_dvd_pow _ (by omega:2≤ c)).trans (cQE x div 0)
  have nz:VH x (D.gj 0).derivative≠0:=by
   refine djx ct x ?_ ?_ (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans l)) ?_ ?_
     (dId z m1) (dId z ((dvd_pow_self _ (by decide:3≠0)).trans m2))
   ·rw[ea,map_mul,map_pow,z];simp
   ·rw[eb,map_mul,map_pow,z];simp
   ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,z];simp
   ·rw[eb,derivative_mul,RA,zero_mul,zero_add,map_mul,map_pow,z];simp
  apply nz
  change eval x ((D.gj 0).derivative.map ι)=0
  rw[←derivative_map]
  obtain ⟨v,k⟩:=l
  change (D.gj 0).map ι=_ at k
  rw[k,derivative_mul,RA,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
  simp
theorem eC7 {r U:K[X]} (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (div:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x))
  (z:VH x r=0):c≤ ordK(x,U):=by
  obtain ⟨V,eq,cp⟩:=aux
  have n:μ (D.gj 2)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr D.GV
  have e:=(le_rootMultiplicity_iff n).mpr (cQE x div 2)
  have vn:(μ V).eval x≠0:=((amh _ _).mp cp x).resolve_left (not_not.mpr z)
  rw[eq,map_mul] at n e
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero vn,add_zero] at e
end
end
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxVertEarth51
