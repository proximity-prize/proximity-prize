import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.PlainSharp60
set_option Elab.async false

set_option linter.all false
section UnitBlockFourthTNodeReady50
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}
section
theorem tnode_up (h g v A B F l m n N κ:K[X])
  (tv:t=g*v)
  (a:(v*h^2)^2*h∣op A κ (N*(B*mix A B F (v*l) m n+F*base A B F))):
  let a:=t^4*(g*A)
  let b:=t^2*(g*B)
  let c:=g*F
  t^18*g^5*h^5∣op a κ (N*(b*mix a b c l (t*(g*m)) (t^3*(g*n))+c*base a b c)):=by
 dsimp only
 rw[mix_pow,base_pow]
 let J:=N*g^2*(B*mix A B F (t*l) (g*m) (g*n)+g^2*F*base A B F)
 have e:N*(t^2*(g*B)*(t^6*g^2*mix A B F (t*l) (g*m) (g*n))+g*F*(t^8*g^4*base A B F)) =
   (t^2)^4*(g*J):=by unfold J;ring
 rw[e,LinearJet.Pencil.Reduced.Equiv.op_power,op_mul_flat _ _ _
  _ (derivative_fourth _) (hasse2_fourth _),mul_comm g A,Span47.Square.op_scale47]
 have ej:J=g^4*(N*(B*mix A B F (v*l) m n+F*base A B F)):=by
  unfold J;rw[tv,mix_scale50];ring
 obtain ⟨W,hw⟩:=a
 exact ⟨W,by rw[ej,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),hw,tv];ring⟩
theorem tnode_move {H m t g h J F L₀ v:K[X]}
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
open B6407Prefix
theorem formula50 (s:KerD45Syzygy D):
  let a:=D.gj 2
  let b:=D.gj 1
  let c:=D.gj 0
  let M:=mix a b c (Mi D 0) (Mi D 1) (Mi D 2)
  let L₁:=base a b c
  D.ResY=a*M^2+b*M*L₁+c*L₁^2:=by
 obtain ⟨p,hp⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 0))
 obtain ⟨q,hq⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 1))
 obtain ⟨r,hr⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 1*D.gj 0))
 let M:=mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
 let L₁:=base (D.gj 2) (D.gj 1) (D.gj 0)
 have e:L₁*s.R^2=(delta s)^2*M:=by
  unfold L₁ M base mix
  rw[add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   jet s 2 0,jet s 2 1,jet s 1 0]
  ring
 have en:planeMap (delta s)≠0:=fun v=>delta_nonzero s
  ((IsFractionRing.injective K[X] RatK) (by simpa using v))
 have em:planeMap M=planeMap L₁*(planeValue s)^2:=by
  change _=_*(planeMap s.R/planeMap (delta s))^2
  rw[div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ en),←map_pow,←map_pow,
   ←map_mul,←map_mul,e,mul_comm]
 have eL:L₁=(p^2+q*r)^2:=by unfold L₁ base;rw[hp,hq,hr,add_pow_char _ _ 2,mul_pow]
 have res:=mapped_native_resultant s (planeMap p) (planeMap q) (planeMap r) 1 (planeMap (p^2+q*r))
  (by rw[hp,map_pow]) (by rw[hq,map_pow]) (by rw[hr,map_pow])
  (by rw[one_pow,one_mul,map_add,map_pow,map_mul])
 rw[(mapped_native_contact_forms s).1] at res
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at res
 change D.ResY=D.gj 2*M^2+D.gj 1*M*L₁+D.gj 0*L₁^2
 apply (IsFractionRing.injective K[X] RatK)
 change planeMap D.ResY=planeMap _
 simp only[map_add,map_mul,map_pow,em,eL] at res ⊢
 rw[res]
 ring
theorem tnode_price (s:KerD45Syzygy D) (tp:TInput47 D t) (ct:ChartNative47 D)
  (h g:K[X]) (hd:h.derivative=1) (hm:h∣Ndom) (ht:h∣t) (hf:h∣D.gj 0) (ge:g=EuclideanDomain.gcd t (D.gj 0))
  (p:Node50 D t h):
  (∀f:Twin s,f.C0.derivative=0→t^18*g^5*h^5∣f.E*f.C0^2)∧t^19*g^6*h^6∣D.ResY:=by
 have hg:h∣g:=by rw[ge];exact EuclideanDomain.dvd_gcd ht hf
 obtain ⟨r,re,rt,_,rc,rp⟩:=g_factor50 tp ct
 rw[←ge] at re
 subst r
 have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn rt
 obtain ⟨v,tv⟩:=rt
 have d0 (A:K[X]) (k:t^2*h∣(t*p.H*A).derivative):t^2∣(t*p.H*A).derivative:=
  (dvd_mul_right _ h).trans k
 obtain ⟨A,aa⟩:=rp _ (jet_deriv50 tp.tn p.hc (d0 _ p.pa) (d0 _ p.pc))
 obtain ⟨B,bb⟩:=rp _ (jet_deriv50 tp.tn p.hc (d0 _ p.pb) (d0 _ p.pc))
 obtain ⟨F,ec⟩:=rc
 have ea:=p.ea;have eb:=p.eb;have pa:=p.pa;have pb:=p.pb;have pc:=p.pc;have pl:=p.pl
 have pm:=p.pm;have pn:=p.pn;have pz:=p.pz
 rw[aa] at ea pa pz
 rw[bb] at eb pb
 rw[ec] at pc pl
 rw[ec,mul_assoc t p.B.derivative] at pm
 rw[bb,mul_assoc t p.A.derivative] at pn
 obtain ⟨m,mm,h0⟩:=tnode_move p.hc gn tv pm
 obtain ⟨n,nn,h1⟩:=tnode_move p.hc gn tv pn
 rw[bb,←mul_assoc v] at h0
 rw[aa,←mul_assoc v] at h1
 have em:=p.em;have en:=p.en
 rw[mm] at em
 rw[nn] at en
 have fz:v*h∣p.L0*A:=by
  apply (mul_dvd_mul_iff_left gn).mp
  rwa [←mul_assoc,←tv,mul_left_comm g]
 obtain ⟨core,div⟩:=tnode_core s h g v A B F (Mi D 0) m n p.H p.L0 p.y tp.tn gn tv hd hm hg ea eb ec rfl em en p.hc
  (tnode_coprime gn tv ec ge) p.ld p.yd pa pb pc pl h0 h1 fz
 constructor
 case right=>
  rw[formula50 s,ea,eb,ec,em,en,mix_pow,base_pow,tv,mix_scale50]
  obtain ⟨W,hw⟩:=div
  refine ⟨W,?_⟩
  linear_combination g^25*v^16*hw
 intro f fc
 have cp:=clear_high tp
 have cg:IsCoprime t (loc (highPlaneSites s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (highPlaneSites s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left (show g∣t from ⟨v,tv⟩)
 apply ((cc.pow_left.mul_left cr.pow_left).mul_left (cc.of_isCoprime_of_dvd_left ht).pow_left).dvd_of_dvd_mul_left
 rw[←site_low f fc,ea,eb,ec,em,en]
 exact tnode_up h g v A B F _ _ _ _ _ tv (core f)
end
section
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
attribute [local irreducible] HeightSlack47
end
section
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
attribute [local irreducible] HeightSlack47
theorem pilotCharge52 (s:KerD45Syzygy D) (tp:TInput47 D t) (ct:B6407Prefix.ChartNative47 D)
  (g:K[X]) (ge:g=EuclideanDomain.gcd t (D.gj 0)) (i:I)
  (hk:D.k i=1) (hx:t.eval (BinaryIRSProfile.domain i)=0)
  (p:Node50 D t (X-C (BinaryIRSProfile.domain i))):
  (∀f:Twin s,f.C0.derivative=0→t^18*g^5*(X-C (BinaryIRSProfile.domain i))^5∣f.E*f.C0^2) ∧
  t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.ResY:=by
 have hd:(X-C (BinaryIRSProfile.domain i):K[X]).derivative=1:=by rw[map_sub,derivative_C,derivative_X,sub_zero]
 have hf:X-C (BinaryIRSProfile.domain i)∣D.gj 0:=by
  have q0:=native_shifted_slope_contact (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,p.ea,p.eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 exact tnode_price s tp ct _ g hd (dvd_iff_isRoot.mpr (locator_root i)) (dvd_iff_isRoot.mpr hx) hf ge p
theorem nodeSummed (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i)))):
  ∃A:Finset I,loc A∣t∧A.card=Tloss47 D t∧t^18*(EuclideanDomain.gcd t (D.gj 0))^5*(loc A)^5∣f.E*f.C0^2:=by
 obtain ⟨g,ge,gt,_,dvd⟩:=clear_move50 f fc tp jet ct
 let A:=Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
 have at':loc A∣t:=by
  rw[←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw[pow_one]
  exact dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2
 refine ⟨A,at',rfl,?_⟩
 rw[←ge]
 have nn:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 (ne_zero_of_dvd_ne_zero tp.tn gt))
 obtain ⟨W,hw⟩:=dvd
 rw[hw]
 apply mul_dvd_mul (dvd_refl _)
 apply loc_dvd_pow
 intro i hi
 obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
 obtain ⟨p⟩:=nodes i hk hx
 have charge:=(pilotCharge52 s tp ct g ge i hk hx p).1 f fc
 rw[hw] at charge
 exact (mul_dvd_mul_iff_left nn).mp charge
theorem nodeWeighted50 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=nodeSummed f fc tp jet ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=clear_peak r cp
 have q:=clear_peak t (clear_high tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (peaks_both f)
 have fee:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
 rw[natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg] at fee
 have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
 rw[pe,ae] at fee
 unfold h at fee
 omega
theorem nodeLimit50 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*HeightSlack47 D ix+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=nodeWeighted50 f fc tp jet ct nodes rn un ur rt cp d
 have b:=roof_sum49 f H M
 omega
end
section
theorem res_power50 (t h A B F l m n H L₀:K[X]) (tn:t≠0) (ht:h∣t)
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
 rw[mix_pow,base_pow]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative):
   v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,derivative_square,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=jet_base50 vn cv (cut A pa) (cut B pb) (cut F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨m₀,hm,pm₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,hn₀,pn₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=jet_mix50 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 have dw:=mix_unit50 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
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
 rw[hm,hn₀,hv,mix_scale50]
 unfold M L₁ at hw
 linear_combination h^25*v^16*hw
theorem t_resultant50 (s:KerD45Syzygy D) (n:Projective47.Normal D t) (jet:Jet50 D t):
  t^19*n.G^6∣D.ResY:=by
 obtain ⟨A,B,m,N,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=jet
 have h1:A=n.G*n.A:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (ha.symm.trans n.a)
 have h2:B=n.G*n.B:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (hb.symm.trans n.b)
 rw[formula50 s]
 rw[n.a,n.b,n.c,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[n.c] at pc pm
 exact res_power50 _ _ _ _ _ _ _ _ _ _ n.tn n.gt cH pa pb pc pm pn pz
theorem t_power52 (s:KerD45Syzygy D) (n:Projective47.Normal D t) (jet:Jet50 D t)
  (tp:TInput47 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i)))):
  B6407Prefix.Sphere47.Power52 D t n.G:=by
 refine ⟨n.simple67,t_resultant50 s n jet,?_⟩
 intro i hk hx
 obtain ⟨p⟩:=nodes i hk hx
 have div:n.G∣EuclideanDomain.gcd t (D.gj 0):=EuclideanDomain.dvd_gcd n.gt ⟨_,n.c⟩
 exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd div 6)) (dvd_refl _)).trans
  (pilotCharge52 s tp ct _ rfl i hk hx p).2
end
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open B6430Wall1R
theorem nodesReady50 (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:Span47.Param47 S 84 f.a)
  (tp:TInput47 (x.d u.z u.hz.mem).D v.t):
  ∀i:I,(x.d u.z u.hz.mem).D.k i=1→ v.t.eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Node50 (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 intro i hk ht
 exact u.nodeInput x hq rt pa tp i (by rwa [←(x.d u.z u.hz.mem).orders]) ht
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlockFourthTNodeReady50

section UnitBlockDarbouxPushSignal51
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem normalize44 (ct:ChartNative47 D) (tp:TInput47 D t)
  (res50:∀n:Projective47.Normal D t,Power52 D t n.G)
  (b:Projective47 D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
   ∃ (A B:K→ K[X]) (g:K[X]),Graph47 D V A B r t u g ix loss ∧
     ∀i∈V,∃c:K[X],c≠0∧IsCoprime r c∧P i=c*A i∧S i=c*B i:=by
 obtain ⟨n⟩:=Projective47.normal47 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>factor47 (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0∧B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,hmul47]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,?_,fun i hi=>⟨d i,(dn i hi).1,(cr i hi).symm,pa i hi,sb i hi⟩⟩
 refine ⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩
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
  rw[pa i hi,sb i hi,mul_assoc,scale_lift47] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact take47 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (grid_unit47 h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
section
set_option maxRecDepth 11000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
structure Ready44 (s:KerD45Syzygy D) (r t u:K[X]) (ix cut ℓ:ℕ) (bonus:ℕ:=0):Prop where
 capMass:ℓ≤D.n0
 du:u.natDegree≤ r.natDegree
 funds:Funds44 (cost D) r.natDegree t.natDegree ix
 reserve:4487180905+38900*D.n3+4850*(off s).card+202575*ix+285442*r.natDegree+54248*u.natDegree+
     369075*t.natDegree+63848*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216596*ℓ+216596*Tloss47 D t <
     19027*cost D+17054*D.n1+401784*cut+20254*D.n0+302400*bonus
 limit:21*(ℓ+Tloss47 D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4≤110500
 time:21*(ℓ+Tloss47 D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4+cost D+
     4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree ≤449600 ∧
    7156000+4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree≤7148420+cost D ∧
    cost D+2*(4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree)+4*r.natDegree+17*t.natDegree+ix≤665340
 roof:ix=0 ∨ Family47.LinearJet.Pencil.Reduced.Roof47.JetRoof48 D ix
def loss44 (D:KerD45Data) (ℓ:ℕ) (t:K[X]):=2001+ℓ+Tloss47 D t
def debt44 (D:KerD45Data) (ℓ:ℕ) (t u g:K[X]):=
  21*(ℓ+Tloss47 D t)+8*(u.natDegree+g.natDegree)+2*t.natDegree+4
def chosenE (D:KerD45Data):=cost D-191000
def drag52 (D:KerD45Data) (ℓ:ℕ) (r t u g:K[X]):=
  2*D.n0+2*ℓ+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+g.natDegree
def floor44 (D:KerD45Data) (ℓ:ℕ) (r t u g:K[X]):=
  7339420+chosenE D-drag52 D ℓ r t u g
def amount44 (D:KerD45Data) (ℓ:ℕ) (t u g:K[X]) (cut width:ℕ):=
  64623600+8*chosenE D+6*cut-(debt44 D ℓ t u g+width)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ cut ℓ bonus:ℕ} {s:KerD45Syzygy D}
variable (a:Graph47 D U P S r t u g ix (loss44 D ℓ t)) (ok:Ready44 s r t u ix cut ℓ bonus)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D ℓ t) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
include a ok in
theorem debt_ok44 {width:ℕ} (hw:width≤2560):
  chosenE D+3*1477060=4*1048575+cost D+45880 ∧
  amount44 D ℓ t u g cut width+(debt44 D ℓ t u g+width)=64623600+8*chosenE D+6*cut ∧
  debt44 D ℓ t u g+width≤113100∧7156000≤ floor44 D ℓ r t u g:=by
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have lim:=ok.limit
  have lo:=ok.funds.tlo
  have tm:=And.intro ok.capMass ok.time
  unfold floor44 drag52 amount44 chosenE debt44
  omega
include a ok in
theorem tax44 {Z₀ width:ℕ} (tr:7339420+chosenE D+239≤ Z₀+drag52 D ℓ r t u g)
  (hw:width≤2560) (band:width≤240∨7339420+chosenE D+10800≤Z₀+drag52 D ℓ r t u g)
  (de:δ≤2)
  (f:13*(F false).cost+12*(F true).cost+25*(495*D.n0+431*D.n1)+
      25*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) ≤
    25*(1755*2097152+778*D.n3+97*(off s).card+64*D.ResY.natDegree))
  (l:13*(R false).cost+12*(R true).cost+25*64*(D.ResY.natDegree+16*ix+4) ≤
    25*64*((20*1048575+9*cost D-4)+9*δ)):
  Funds44.scheme52 (cost D) r.natDegree t.natDegree ix δ (amount44 D ℓ t u g cut width) Z₀ (chosenE D) cut
   ((F false).cost+(R false).cost) ((F true).cost+(R true).cost) bonus:=by
  apply Funds44.scheme52_intro
  have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
   (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
  have fee:=ok.reserve
  obtain ⟨ec,eq,_,_⟩:=debt_ok44 a ok hw
  have pay:10100*width+2248*(7339420+chosenE D)≤10100*240+2248*(Z₀+drag52 D ℓ r t u g):=by
    clear * - tr hw band
    omega
  unfold drag52 at pay
  unfold debt44 at eq
  clear * - pay gd de f l fee ec eq
  have o:4≤20*1048575+9*cost D:=by omega
  zify [o] at pay gd de f l fee ec eq ⊢
  linarith only[pay,gd,de,f,l,fee,ec,eq]
end Crop51
end
end
section
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ cut ℓ bonus:ℕ} {s:KerD45Syzygy D}
variable (a:Graph47 D U P S r t u g ix (loss44 D ℓ t)) (ok:Ready44 s r t u ix cut ℓ bonus)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D ℓ t) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem band44 (de:δ≤2) {j:K} (hj:j∈U):
  floor44 D ℓ r t u g≤ T j+J j∧T j+J j≤9120000:=by
  obtain ⟨A,R₀,_,_,h₀,k₀,e₀,_⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,_⟩:=p j hj
  have lo:=ok.funds.tlo
  have hi:=ok.funds.thi
  have il:=ok.funds.ilo
  have b:=(a.base j hj).2.1
  rw[natDegree_mul (a.base j hj).1 a.tn] at h₁
  unfold floor44 chosenE drag52
  unfold loss44 at e₀
  constructor
  ·have lm:=ok.capMass
   clear * - h₀ h₁ e₀ e₁ lo lm
   omega
  ·clear * - k₀ k₁ h₀ h₁ de hi il b
   omega
include a ok q p in
theorem window44 (de:δ≤2) (many:59000000000≤ U.card):
  ∃ (V:Finset K) (Z₀ width:ℕ),V⊆U∧73000000≤ V.card ∧
   7339420+chosenE D+239≤ Z₀+drag52 D ℓ r t u g∧Z₀≤12000000 ∧
   width≤2560 ∧ (width≤240∨7339420+chosenE D+10800≤Z₀+drag52 D ℓ r t u g) ∧
   ∀j∈V,T j+J j≤ Z₀∧Z₀≤ T j+J j+width:=by
  let b:=floor44 D ℓ r t u g
  -- The first 45 intervals are narrower. Beyond them the increase in Z₀
  -- pays for the wider intervals in tax44.
  let k (j:K):=if T j+J j<b+10800 then (T j+J j-b)/240 else 45+(T j+J j-b-10800)/2561
  have n:7156000≤ b:=(debt_ok44 a ok (le_refl 2560)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 808:=by
   have ht:=band44 a ok q p de hj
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
  have low:b≤9120000:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact le_trans (band44 a ok q p de hj).1 (band44 a ok q p de hj).2
  have floor:7339420+chosenE D≤b+drag52 D ℓ r t u g:=by unfold b floor44;omega
  by_cases first:i<45
  ·refine ⟨U.filter (fun j=>k j=i),b+240*i+239,240,Finset.filter_subset _ U,c.le,
      by omega,by omega,by decide,Or.inl le_rfl,?_⟩
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   have s:b≤ T j+J j:=(band44 a ok q p de hj).1
   unfold k at e
   split at e<;>omega
  refine ⟨U.filter (fun j=>k j=i),b+10800+2561*(i-45)+2560,2560,
    Finset.filter_subset _ U,c.le,by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have low:b≤ T j+J j:=(band44 a ok q p de hj).1
  unfold k at e
  split at e<;>omega
end
section
include a ok q p in
theorem credit44 (de:δ≤2) {j:K} (hj:j∈U) (red:(S j).natDegree+cut≤r.natDegree)
  {Z₀ width:ℕ} (hw:width≤2560) (tr:T j+J j≤ Z₀∧Z₀≤ T j+J j+width)
  (plan:Bool):
  earns44 (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if plan then amount44 D ℓ t u g cut width+Z₀+8*cut-(7293540+2*chosenE D)
    else amount44 D ℓ t u g cut width) Z₀:=by
  obtain ⟨A,R₀,hm,_,h₀,k₀,e₀,p₀⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1⟩
  have l:=debt_ok44 a ok hw
  have redc:cut≤c:=by unfold c;omega
  clear * - tr hm h₀ h₁ e l redc de
  unfold loss44 at hm
  unfold debt44 at l
  have pos:7293540+2*chosenE D≤amount44 D ℓ t u g cut width+Z₀:=by clear * - l;omega
  cases plan<;>norm_num<;>omega
include a ok q p in
theorem window71 (de:δ≤2) (many:59000000000≤ U.card):
  ∃ (V V₀:Finset K) (Z₀ width:ℕ),V⊆U∧73000000≤ V.card ∧
   U.card≤V.card+1200000 ∧ V₀⊆V ∧ 140≤V₀.card ∧
   7339420+chosenE D+239≤ Z₀+drag52 D ℓ r t u g∧Z₀≤12000000 ∧
   width≤2560 ∧ (width≤240∨7339420+chosenE D+10800≤Z₀+drag52 D ℓ r t u g) ∧
   ∀j∈V,(j∈V₀→T j+J j≤ Z₀)∧Z₀≤ T j+J j+width ∧ T j+J j≤12000000:=by
  let b:=floor44 D ℓ r t u g
  let k (j:K):=(T j+J j-b)/240
  have n:7156000≤ b:=(debt_ok44 a ok (le_refl 2560)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 8200:=by
   have ht:=band44 a ok q p de hj
   rw[Finset.mem_range]
   unfold k
   omega
  let bucket (i:ℕ):=U.filter (fun j=>k j=i)
  let big:=(Finset.range 8200).filter fun i=>140≤(bucket i).card
  have hit:big.Nonempty:=by
   by_contra no
   have h:∀i∈Finset.range 8200,(U.filter (fun j=>k j=i)).card≤139:=by
    intro i hi
    by_contra! hh
    exact no ⟨i,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
   have c:=Finset.sum_le_sum h
   rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 8200) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,hmin⟩:=Finset.exists_min_image big id hit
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
  have bu:b≤9120000:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact le_trans (band44 a ok q p de hj).1 (band44 a ok q p de hj).2
  have floor:7339420+chosenE D≤b+drag52 D ℓ r t u g:=by unfold b floor44;omega
  refine ⟨V,bucket i,b+240*i+239,240,Finset.filter_subset _ _,by omega,low,first,c,
      by omega,by omega,by decide,Or.inl le_rfl,?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have s:b≤ T j+J j:=(band44 a ok q p de hj).1
  have h:=(band44 a ok q p de hj).2
  unfold k at e
  refine ⟨?_,by omega,by omega⟩
  intro hj'
  have eq:=(Finset.mem_filter.mp hj').2
  unfold k at eq
  omega
include a ok q p in
theorem credit71 (de:δ≤2) {j:K} (hj:j∈U) (red:(S j).natDegree+cut≤r.natDegree)
  (gain:5*1479061+8*(cut+bonus)+8*(S j).natDegree≤
    5*((fitsProjective47 D (P j) (S j*t) t).card+loss44 D ℓ t)+8*r.natDegree)
  {Z₀ width T':ℕ} (hw:width≤2560) (tr:T j+J j≤ T'∧Z₀≤ T j+J j+width)
  (plan:Bool):
  earns73 (cut+bonus) (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if plan then amount44 D ℓ t u g cut width+Z₀+8*cut-(7293540+2*chosenE D)
    else amount44 D ℓ t u g cut width) T':=by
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
   have l:=debt_ok44 a ok hw
   have redc:cut≤c:=by unfold c;omega
   have gap73:c+(S j).natDegree=r.natDegree:=by unfold c;omega
   clear * - tr hm h₀ h₁ e l redc de gain gap73 hm73
   unfold loss44 at hm gain
   unfold debt44 at l
   have pos:7293540+2*chosenE D≤amount44 D ℓ t u g cut width+Z₀:=by clear * - l;omega
   cases plan<;>norm_num<;>omega
end
end Crop51
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
section
include N NL in
theorem recoverGraph44 {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:59000000000≤ U.card)
  (inj:Set.InjOn u.tag47 ↑U)
  (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y*v.t))
  (M G:K[X])
  (ct:ChartNative47 (x.d u.z u.hz.mem).D)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  (a:Graph47 (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
    (Roof47.excess v u.z) (loss44 (x.d u.z u.hz.mem).D ℓ v.t))
  (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.ResY)
  (cut:ℕ) (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree)
  (gain:let D:=(x.d u.z u.hz.mem).D
       ∀y∈U,5*1479061+8*(cut+bonus)+8*(E' y).natDegree≤
        5*((fitsProjective47 D (A y) (E' y*v.t) v.t).card+loss44 D ℓ v.t)+8*(p.r u.z).natDegree)
  (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) cut ℓ bonus):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧73000000≤ V.card ∧ U.card≤V.card+1200000 ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  intro D
  have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.tag47 y:=
   (u.cancel_eq44 (sub hy) (divs y hy)).1
  have dy (y:K) (hy:y∈U):E(u.tag47 y) D.f0=E(u.tag47 y) D.f1*d.d1 (u.tag47 y):=
   u.tagD51 N x (sub hy)
  have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
  obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s k clean u.tag47 eq dy
  obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a ok.roof ct ne u.tag47 eq dy
  obtain ⟨W,W₀,Z₀,width,sw,nw,almost,ss,small,tr,zmax,hw,band,pay⟩:=window71 a ok f top de many
  have m:(W.image u.tag47).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
  have b:=ok.funds.blo
  obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok hw
  have tax:=tax44 a ok tr hw band de c₀ c₁
  have time:7293540+2*chosenE D+(debt44 D ℓ v.t M G+width)≤Z₀+213000:=by
   have gd:=natDegree_le_of_dvd a.gt a.tn
   have tm:=And.intro ok.capMass ok.time
   dsimp only[D]
   clear * - tm tr e₀ gd hw band
   unfold debt44
   unfold drag52 at tr band
   omega
  have n₀:140≤(W₀.image u.tag47).card:=by
    rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑U from ss.trans sw))]
    exact small
  let bill71 (y:K):=max Z₀ (T y+J y)
  have d₀:=fun (y:K) (hy:y∈W)=>credit71 a ok f top de (sw hy) (red y (sw hy)) (gain y (sw hy)) hw
    (show T y+J y≤bill71 y∧Z₀≤T y+J y+width from ⟨le_max_right _ _,(pay y hy).2.1⟩)
  have smallBill71 (y:K) (hy:y∈W) (hy':y∈W₀):bill71 y=Z₀:=max_eq_left ((pay y hy).1 hy')
  have topBill71 (y:K) (hy:y∈W):bill71 y≤12000000:=max_le zmax (pay y hy).2.2
  obtain ⟨V,sv,nv,result⟩:=u.tagPlans44 N NL (cut:=cut) x ch W (sw.trans sub)
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) W₀ ss n₀ A (fun j=>E' j*v.t) (fun y hy=>divs y (sw hy))
   (fun y hy=>by
    have small:=red y (sw hy)
    have prod:=natDegree_mul_le (p:=E' y) (q:=v.t)
    omega)
   δ (by omega) h' f' view (b.trans (le_trans (show 9030≤1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
   (chosenE D) (amount44 D ℓ v.t M G cut width) Z₀ (debt44 D ℓ v.t M G+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*cut)).trans_eq e₁.symm) dl time zmax (by
     have gd:=natDegree_le_of_dvd a.gt a.tn
     have tm:=And.intro ok.capMass ok.time
     try dsimp only[D]
     clear * - gd tm tr e₀ de
     unfold drag52 at tr
     omega) tax
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [Bool.false_eq_true,ite_false] using d₀ y hy false⟩)
   (fun y hy=>⟨bill71 y,smallBill71 y hy,topBill71 y hy,by simpa only [ite_true] using d₀ y hy true⟩)
  have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
  exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,by omega,result⟩
end
section
end
end LinearJet.Pencil.Reduced.Equiv
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
section
def point (i:I):L:=ι (BinaryIRSProfile.domain i)
def countSet (D:KerD45Data) (A B:L[X]):=
  Finset.univ.filter (fun i:I=>A.eval (point i)=ι (D.y i)*B.eval (point i))
def hasHits (D:KerD45Data) (T:K[X]) (A B:L[X]) (ℓ:ℕ:=D.n0):Prop:=
  1477060≤(countSet D A B \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T
theorem point_inj:Function.Injective point:=fun _ _ h=>
  BinaryIRSProfile.domain.injective ((ι).injective h)
theorem shrink {ℓ:ℕ} {p q A B c T:K[X]} (D:KerD45Data)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:1477060≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
  hasHits D T (A.map ι) (B.map ι) ℓ:=by
  have sub:fitsProjective47 D p (q*T) T⊆countSet D (A.map ι) (B.map ι):=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   apply Finset.mem_filter.mpr
   refine ⟨m,?_⟩
   rw[point,eval_map_apply,eval_map_apply,←map_mul]
   exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
  unfold hasHits
  refine le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card ?_) _) _)
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
end
section
include N NL in
theorem promote {h f A g:BiPoly K} {y:RatK} {p q:K[X]}
  (qn:q≠0) (eq:φ p=φ q*y)
  (dy:E(y) f=E(y) h*d.d1 y)
  (ok:E(y) g≠0∧E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
  let r:=ψ (μ p)/ψ (μ q)
  r=liftRat K L y ∧
  V(r) (g.map μ)≠0 ∧
  V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r ∧
  V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
  intro r
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
  have e:r=liftRat K L y:=by
   unfold r
   rw[←liftRat_map,←liftRat_map,←map_div₀,eq,mul_div_cancel_left₀ _ n]
  obtain ⟨e₁,e₂⟩:=liftRat_d12 N NL y
  rw[e,←liftRat_eval,←liftRat_eval,←liftRat_eval,←liftRat_eval,←e₁,←e₂,ok.2,dy]
  simp only[map_mul,map_pow]
  exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
end
end Field44
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
section
theorem one44 {ℓ:ℕ} {U:Finset K} {M:K[X]}
  (pr:Projective47 D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (2001+D.n0+Tloss47 D v.t))
  (strong:∀y∈U,1477060≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
      (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (sub:U⊆u.V) {y:K} (hy:y∈U) (limit:ℕ)
  (cut:limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree):
  ∃A B:K[X],IsCoprime A B∧B≠0∧φ A=φ B*u.tag47 y ∧
    A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree ∧
    B.natDegree+limit≤(p.r u.z).natDegree+v.t.natDegree ∧
    hasHits D v.t (A.map ι) (B.map ι) ℓ ∧
    ∃c:K[X],IsCoprime (p.r u.z) c∧u.numer y=c*A∧p.r y*v.t=c*B:=by
  obtain ⟨A,B,c,pa,qb,cp⟩:=Sphere47.factor47 (u.numer y) (u.denom y) (u.dn (sub hy))
  have n:=u.dn (sub hy)
  rw[qb] at n
  have r:=pr.base y hy
  have k:IsCoprime (p.r u.z) c:=
   (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
  obtain ⟨eq,bn,ad⟩:=u.cancel_eq44 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
  refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (strong y hy),c,k,pa,qb⟩
  have b:=u.height47 (sub hy)
  rw[qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
  let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
  have ha:h∣c*A:=by rw[←pa];exact EuclideanDomain.gcd_dvd_right _ _
  have hb:h∣c*B:=by rw[←qb,denom];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
  have hc:h∣c:=by
   obtain ⟨a,b,eq⟩:=cp
   have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
   rwa [show a*(c*A)+b*(c*B)=c*(a*A+b*B) by ring,eq,mul_one] at k
  have lim:=cut.trans (natDegree_le_of_dvd hc (left_ne_zero_of_mul n))
  omega
end
end LinearJet.Pencil.Reduced.Equiv
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
def target (D:KerD45Data):L→ L:=Function.extend point (fun i=>ι (D.y i)) (fun _=>0)
theorem target_eq (D:KerD45Data) (i:I):target D (point i)=ι (D.y i):=point_inj.extend_apply _ _ _
def rateOf (k:ℕ):ℕ:=if k=0 then 0 else if k=1 then 4 else 10
end Field44
end
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlockDarbouxPushSignal51

section UnitBlockDarbouxVertFiber51
section
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
open Jet51
variable {h f A B g p:L[X][X]}
section
theorem quartic_bez (a b c u v z:L[X]) (p:u^2=(a*c).derivative)
  (q:v^2=(a*b).derivative) (r:z^2=(b*c).derivative) (n:u^2+v*z≠0):
  ∃t:L[X],t≠0∧∃m l:L[X][X],C t=quartic a b c*m+dXBi (quartic a b c)*l:=by
  have e (x y s:L[X]) (a:s^2=(x*y).derivative):
    (C s:L[X][X])^2=C x*C y.derivative-C x.derivative*C y:=by
   rw[←map_pow,a,derivative_mul,map_add,map_mul,map_mul,CharTwo.sub_eq_add,add_comm]
  have p':=e a c u p
  have q':=e a b v q
  have r':=e b c z r
  let T:L[X][X]:=C u^2-C v^2*X^2
  refine ⟨(u^2+v*z)*(u^2-v*z),mul_ne_zero n (by rw[CharTwo.sub_eq_add];exact n),
   C b.derivative*C v^2-C a.derivative*T,C a*T-C b*C v^2,?_⟩
  rw[quartic_dx,map_mul,map_add,map_sub,map_pow,map_mul]
  rw[show (C u^2+C v*C z)*(C u^2-C v*C z)=
    (C u^2)^2-(C v:L[X][X])^2*C z^2 by ring]
  unfold T quartic
  rw[p',q',r']
  ring
end
section
theorem quartic_mid (a b c:L[X]):
  hasseDeriv 2 (quartic a b c)=C b:=by
  rw[quartic,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,map_add,map_add,
    hasseDeriv_monomial,hasseDeriv_monomial,hasseDeriv_C _ _ (by decide),
    CharTwo.natCast_eq_mod (Nat.choose 4 2),show Nat.choose 4 2%2=0 by decide,
    Nat.cast_zero,zero_mul,monomial_zero_right,zero_add,add_zero,show Nat.choose 2 2=1 by decide,Nat.cast_one,one_mul]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
def spots:Finset L:=Finset.univ.image point
theorem on_grid {W:Finset L} (inc:spots⊆W) (a:Option L→ℝ)
  (an:a none=0) (off:∀x,(¬∃i,point i=x)→ a (some x)=0):
  ∑x∈places W,a x=∑i,a (some (point i)):=by
  rw[places,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
  have e:∑x∈spots,a (some x)=∑x∈W,a (some x):=by
   apply Finset.sum_subset inc
   intro x _ no
   apply off
   rintro ⟨i,rfl⟩
   exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw[←e,spots,Finset.sum_image point_inj.injOn]
end
section
def badge (D:KerD45Data) (i:I):ℕ:=if 2≤ D.k i then 1 else 0
def marks (D:KerD45Data):L→ℕ:=Function.extend point (badge D) (fun _=>0)
def badgeLow (D:KerD45Data) (T:K[X]) (i:I):ℕ:=
 if 2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def marksLow (D:KerD45Data) (T:K[X]):L→ℕ:=
 Function.extend point (badgeLow D T) (fun _=>0)
theorem marksLow_eq (D:KerD45Data) (T:K[X]) (i:I):
  marksLow D T (point i)=badgeLow D T i:=point_inj.extend_apply _ _ _
theorem off_marksLow (D:KerD45Data) (T:K[X]) {x:L} (no:¬∃i,point i=x):
  marksLow D T x=0:=Function.extend_apply' _ _ _ no
theorem marks_eq (D:KerD45Data) (i:I):marks D (point i)=badge D i:=point_inj.extend_apply _ _ _
theorem off_marks (D:KerD45Data) {x:L} (no:¬∃i,point i=x):marks D x=0:=
  Function.extend_apply' _ _ _ no
end
section
def token (D:KerD45Data):Option L→ℕ
 | none=>0
 | some x=>marks D x
theorem token_le (D:KerD45Data) (x:Option L):token D x≤1:=by
  cases x with
  | none=>exact Nat.zero_le _
  | some x=>
   rw[token]
   by_cases c:∃i,point i=x
   ·obtain ⟨i,rfl⟩:=c
    rw[marks_eq,badge]
    split<;> omega
   rw[off_marks D c];omega
end
end Field44
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
section
end
end LinearJet.Pencil.Reduced.Equiv
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
section
variable {s:KerD45Syzygy D}
theorem det44 (t:Twin s):t.p^2+t.q*t.r≠0:=by
  rw[t.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
   (pow_ne_zero _ (loc_nonzero _))) t.cn
theorem hbez44 (t:Twin s):
  ∃v:K[X],v≠0∧∃m l:BiPoly K,C v=D.f1*m+dXBi D.f1*l:=by
  rw[nativeQuartic51]
  exact quartic_bez _ _ _ _ _ _ t.p2 t.q2 t.r2 (det44 t)
theorem hmid44 (t:Twin s):∃b:K[X],b≠0∧hasseDeriv 2 D.f1=C b:=by
  refine ⟨D.gj 1,?_,by rw[nativeQuartic51,quartic_mid]⟩
  intro z
  apply pow_ne_zero 2 t.qn
  rw[t.q2,z,mul_zero,derivative_zero]
theorem hres44 (t:Twin s) (ct:ChartNative47 D)
  {V:Finset RatK} {A a:BiPoly K} {e:ℕ}
  (j:Recovered d D.f1 D.f0 A a 1300 V) (bd:A.natDegree≤ e):
  resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have hd:(D.f1.map μ).natDegree=4:=ct.hc
  have fd:(D.f0.map μ).natDegree≤5:=ct.fc
  have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
  rw[natDegree_map_eq_of_injective mi] at hd fd
  rw[resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
  exact jet_res j.jet j.rel (hbez44 t) (hmid44 t) hd fd rn bd
end
section
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
section
structure Survey (D:KerD45Data) (T:K[X]) (ix b:ℕ) (dL:Hasse (FractionRing L[X]))
  (a A:BiPoly L) where
  labels:Finset K
  n:70000000≤ labels.card
  P:(↥labels)→ L[X]
  Q:(↥labels)→ L[X]
  tier:Vert (1048575+ix) (cost D) a A
  frame:Push.Frame (1048575+ix) tier.G (4*(1048575+ix)+cost D) tier.J tier.e
   a (D.f1.map μ) A P Q
  qd:∀i,(Q i).natDegree≤ b+T.natDegree
  eq:∀i,let y:=ψ (P i)/ψ (Q i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
  hits:∀i,hasHits D T (P i) (Q i)
  clean:∀i,SplitT (D.f1.map μ) a (μ T) (Q i)
  tn:T≠0
  ct:ChartNative47 D
  cap:∀i,D.k i≤3
end
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def W:Finset L:=spots ∪ (μ (D.gj 2)).roots.toFinset ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
  Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:spots⊆t.W:=by intro x h;simp[W,h]
theorem leading60:(μ (D.gj 2)).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only[W,Finset.mem_union];tauto
theorem ih (i:↥t.labels):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
  intro x h
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
include NL in
theorem raw (x:Option L) (i:↥t.labels):
  X^(3*valueG W₀ H₀ 4 h₀ t.P t.Q x i+2*varG W₀ t.tier.G a x) ∣
  X^(2*tord (μ T) x)*Push.form (chart W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x i) (dn t.Q x i):=by
  have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
  have r:=t.frame.sheet.rawVertical NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
   t.tier.low t.frame.hc t.tier.ge t.frame.fn x i
  rw[t.frame.var_eq] at r
  exact r
end
section
theorem badge_gen {ι':Type} [Fintype ι'] (k:ι'→ℕ)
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
theorem totalToken:(∑x∈places t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
  rw[on_grid t.inc _ (by rw[token,Nat.cast_zero]) (fun x n=>by simp[token,off_marks D n])]
  simp_rw[token,marks_eq]
  unfold n0 n1
  exact badge_gen D.k BinaryIRSProfile.card_index
theorem totalG:(∑x∈places t.W,(varG W₀ t.tier.G a x:ℝ))=(t.tier.G:ℝ):=
  t.frame.totalG t.W t.ig
theorem totalA:(∑x∈places t.W,∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=massV H₀ 4 t.Q:=
  t.frame.hSheet.totalV t.W t.ih
theorem totalRes:(∑x∈places t.W,(varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)) ≤
  (t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ):=
  t.frame.totalRes t.W
theorem totalQ:(∑i,((t.Q i).natDegree:ℝ))≤
   (Fintype.card (↥t.labels):ℝ)*((b:ℝ)+T.natDegree):=by
  have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
  rw[Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
  exact_mod_cast e
end
end Survey
end
end Field44
end
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem slope_zero (hd:h.natDegree≤4) (fd:f.natDegree≤5)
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
   simp only[map_add,map_mul,frmRat h 4 hd hn ye,frmRat f 5 fd hn ye,eq]
   linear_combination (φ Q^5*V(φ P/φ Q) h)*der-(φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
  have hn':evalRingHom x (form h 4 P Q)=0:=by
   rw[form_map,hy];simp[form]
  have d₀:=congrArg (evalRingHom x) r
  rw[map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at d₀
  rw[form_map,form_eval _ _ _ _ (show evalRingHom x Q≠0 from qn)
     (natDegree_map_le.trans fd)] at d₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_right qn)).resolve_left (pow_ne_zero _ qn)
omit [CharP L 2] in
theorem slope_residue (x:L) (p:BiPoly L):
  (p.map (shifted x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,coe_evalRingHom]
  exact (show (taylor x (p.coeff i)).eval 0= _ by rw[←coeff_zero_eq_eval_zero,taylor_coeff_zero])
theorem triple (x α:L) (p:BiPoly L) (a:OrdinaryOrder (shiftBi x α p) 3):
  (X-C α)^3∣p.map (evalRingHom x):=by
  have e:taylor α (p.map (evalRingHom x))=(shiftBi x α p).map (evalRingHom 0):=by
   rw[shiftBi,peelShift,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
     slope_residue,taylor_apply,add_comm]
  rw[←taylor_power_dvd,e]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  exact a 0 i (by omega)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
end UnitBlockDarbouxVertFiber51

section UnitBlockDarbouxVertEarth51
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
attribute [local irreducible] HeightSlack47
open Twin.Cool.Link.Root
theorem nodeWeighted51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=nodeSummed f fc tp jet ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=clear_peak r cp
 have q:=clear_peak t (clear_high tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^7) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^7) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (peaks_both f)
 let o:=off s \ peaks D
 have nco:loc o∣loc (nativeHighSites D):=
  LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.1⟩)
 have no:loc o∣f.E:=by
  refine dvd_trans ?_ (Route51.off_dvd f)
  rw[←pow_one (loc o)]
  apply loc_dvd_pow
  intro i hi
  rw[pow_one]
  exact loc_factor i _ (Finset.mem_sdiff.mp hi).1
 have np:IsCoprime (loc (peaks D)) (loc o):=by
  apply Route51.clean_loc
  intro i hi
  unfold loc
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e=>(Finset.mem_sdiff.mp hi).2
   ((BinaryIRSProfile.domain.injective e).symm ▸ hj))
 have p':=cp.of_isCoprime_of_dvd_right nco
 have q':=(clear_high tp).of_isCoprime_of_dvd_right nco
 have r4:IsCoprime (r^12*U^7*(t^18*h^5*(loc A)^5)) (loc o):=
  (p'.pow_left.mul_left (p'.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q'.pow_left.mul_left (q'.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q'.of_isCoprime_of_dvd_left at').pow_left)
 have div2:=(r4.mul_left np.pow_left).mul_dvd div (dvd_mul_of_dvd_left no _)
 have fee:=natDegree_le_of_dvd div2 (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
 have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
 have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _))) (loc_nonzero _),loc_deg,
   natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ (loc_nonzero _)),natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
  natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
  natDegree_mul f.en (pow_ne_zero _ f.cn),natDegree_pow,natDegree_pow,natDegree_pow,
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,loc_deg,loc_deg] at fee
 have pe:(peaks D).card=D.n3:=by unfold peaks n3;congr 1
 rw[pe,ae] at fee
 have many:(off s).card≤ o.card+(peaks D).card:=Finset.card_le_card_sdiff_add_card
 rw[pe] at many
 unfold h at fee
 omega
theorem nodeLimit51 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:B6407Prefix.ChartNative47 D)
  (nodes:∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D t (X-C (BinaryIRSProfile.domain i))))
  {r U:K[X]} (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r t) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
  12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*ix+2*HeightSlack47 D ix+10*D.n3+(off s).card+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have a:=nodeWeighted51 f fc tp jet ct nodes rn un ur rt cp d
 have b:=roof_sum49 f H M
 omega
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
theorem bottom3 (p q:BiPoly L) (hp:OrdinaryOrder q 5)
  (hu:OrdinaryOrder (corrected p q) 7):OrdinaryOrder p 3:=by
  intro i j ij
  have e:=hu (i+1) j (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
  rcases j with _|k
  ·simpa only [coeff_X_mul_zero,coeff_zero,add_zero] using e
  rw[coeff_X_mul,hp _ _ (by omega),add_zero] at e
  exact e
theorem lead_res (x:L) (p q:BiPoly L) (r:ℕ) (u:BiPoly L)
  (eq:p.map (shifted x)=C (X^(r+1))*u)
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
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
include NL in
theorem geometry (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j) {r:ℕ} {u:BiPoly L}
  (hfac:chart W₀ H₀ h₀ (some (point j))=C (X^(r+1))*u):
  ∃f₀:L[X],f₀≠0∧f₀.natDegree≤5∧(X-C (ι (D.y j)))^3∣f₀ ∧
   (r=0→ f₀.derivative=u.map (evalRingHom 0))∧(r≠0→ f₀.derivative=0) ∧
   ∃y:↥t.labels→ L,∀i,
    (up W₀ t.P t.Q (some (point j)) i).eval 0=y i*(dn t.Q (some (point j)) i).eval 0 ∧
    (dn t.Q (some (point j)) i).eval 0≠0∧f₀.eval (y i)=0:=by
  let f:=D.f0.map μ
  let x:=point j
  let α:=ι (D.y j)
  have hp:(h₀).map (shifted x)=C (X^(r+1))*u:=hfac
  have hy:(h₀).map (evalRingHom x)=0:=by
   rw[←slope_residue,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow (Nat.succ_ne_zero r),C_0,zero_mul]
  have flat (p:BiPoly L):residue (shiftBi x 0 p)=p.map (evalRingHom x):=by
   rw[shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
   exact slope_residue x p
  have e:f.map (evalRingHom x)≠0:=by
   have m:=t.ct.prim x
   rw[flat,flat] at m
   exact m.resolve_right (not_not.mpr hy)
  have b:OrdinaryOrder (shiftBi x α f) 3:=by
   by_cases k:D.k j=2
   ·exact (t.ct.two j k).2.1
   have l:=t.cap j
   have z:=t.ct.three j (by omega)
   exact bottom3 _ _ z.1 z.2.2
  have l:=lead_res x h₀ f r u hp (fun z=>(Mirror51.native D z).2.2)
    (fun z=>(Mirror51.native D z).1)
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
   have rn:R.eval x≠0:=(pair_good cp x).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   exact left_ne_zero_of_mul bz
  have z (P:L[X]):eval 0 (uni 0 P (some x))=P.eval x:=by
   change eval 0 (taylor x P)=_
   rw[←coeff_zero_eq_eval_zero,taylor_coeff_zero]
  refine ⟨(z (t.P i)).trans ?_,(z _).symm ▸ qn,slope_zero NL t.ct.hc.le t.ct.fc x qn hy (t.eq i).1⟩
  change (t.P i).eval x=_*eval 0 (uni 0 (t.Q i) (some x))
  rw[z,div_mul_cancel₀ _ qn]
end Survey
noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def excess44 (z:ℝ) (x:Option L):ℝ:=
 let n:ℝ:=Fintype.card (↥t.labels)
 let p:=wage t.P t.Q (target D) (marksLow D T)
 let η:=z*1413/2000-3
 6*(z/n)*(∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
 6*(z/n)*η*(∑i,(p x i:ℝ))+(29-3*(z*1413/2000)^2)*(token D x:ℝ)+
 (38/3+4*z*(1-1413/2000)-2*(t.tier.e:ℝ)/3)*(varG W₀ t.tier.G a x:ℝ)-
 (varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)-
 3*(z/n)^2*(∑i,∑j,metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem totalMetricW:
  let p:=wage t.P t.Q (target D) (marksLow D T)
  (∑x∈places t.W,∑i,∑j,metricW W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)≤
  3*massV H₀ 4 t.Q+2*(Fintype.card (↥t.labels):ℝ)*t.tier.G+
    2*massK t.W p+(Fintype.card (↥t.labels):ℝ)*(2097152-(D.n0:ℝ)-D.n1)+areaD W₀ t.Q:=by
  intro p
  have e:=t.frame.totalMetricW t.W t.ig t.ih p (token D)
  rwa [t.totalToken] at e
end Survey
end
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def tr51 (j:I):K[X]→+* L[X]:=(shifted (point j)).comp μ
theorem tr_dvd51 (j:I) (m:ℕ) (u:K[X]):
  X^m∣tr51 j u↔(X-C (BinaryIRSProfile.domain j))^m∣u:=by
 change X^m∣taylor (ι (BinaryIRSProfile.domain j)) (u.map ι)↔_
 rw[taylor_power_dvd,←Polynomial.map_dvd_map' ι (x:=(X-C (BinaryIRSProfile.domain j))^m)]
 simp only[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
theorem tr_src51 (j:I):
  chart W₀ H₀ h₀ (some (point j))=
    C (tr51 j (D.gj 2))*X^4+C (tr51 j (D.gj 1))*X^2+C (tr51 j (D.gj 0)):=by
  rw[Push.chart,Projective47.h0]
  simp only[Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,tr51,
   RingHom.comp_apply]
theorem tr_eval51 (j:I):
  (Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j)))=
  tr51 j (D.gj 2*C (D.y j)^4+D.gj 1*C (D.y j)^2+D.gj 0):=by
  have e:tr51 j (C (D.y j))=C (ι (D.y j)):=by
   change taylor _ ((C (D.y j)).map ι)=_
   rw[map_C,taylor_C]
  rw[tr_src51]
  simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,_root_.map_add,_root_.map_mul,_root_.map_pow,e]
theorem tr_deg51 (j:I) {d:ℕ} {u:BiPoly L}
  (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u):
  ∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k:=by
  intro k
  rw[←tr_dvd51]
  have div(k:ℕ):X^d∣(Push.chart W₀ H₀ h₀ (some (point j))).coeff k:=by
   rw[fac,coeff_C_mul];exact dvd_mul_right _ _
  have c:=div (2*k.val)
  rw[tr_src51] at c
  fin_cases k<;>simpa [coeff_C_mul,coeff_X_pow,coeff_C] using c
theorem tr_ready51 (j:I) (kj:2≤ D.k j):
  X∣tr51 j (D.gj 1)∧X∣(Push.chart W₀ H₀ h₀ (some (point j))).eval (C (ι (D.y j))):=by
  rw[tr_eval51,←pow_one (X:L[X]),tr_dvd51,tr_dvd51]
  exact ⟨(pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
      (B6407HighThreeProfile.native_middle_contact (D:=D) j),
     (pow_dvd_pow _ (by omega:1≤2*D.k j-1)).trans (recv47 D j)⟩
theorem tr_type51 (j:I):
  (X^2∣tr51 j (D.gj 1)∧X^4∣(Push.chart W₀ H₀ h₀ (some (point j))).eval
   (C (ι (D.y j))))↔markFour51 D j:=by
  rw[tr_eval51,tr_dvd51,tr_dvd51]
  rfl
theorem fees51 (j:I) (kj:2≤ D.k j) (i:↥t.labels):
  wage t.P t.Q (target D) (marksLow D T) (some (point j)) i =
  if (t.P i).eval (point j)=ι (D.y j)*(t.Q i).eval (point j) then 1 else 0:=by
 rw[wage,target_eq,marksLow_eq,badgeLow,if_pos (Or.inl kj)]
end
section
include NL in
theorem bench44 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j):
  let x:=some (point j)
  Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x) (dn t.Q x)
   (valueG W₀ H₀ 4 h₀ t.P t.Q x)
   (wage t.P t.Q (target D) (marksLow D T) x) (ι (D.y j)) (varG W₀ t.tier.G a x):=by
  intro x
  apply t.frame.bench51 _ _ _ t.tier.low (t.fees51 j kj)
  intro i
  have b:=t.raw NL x i
  have tp:tord (μ T) x=0:=by
   apply rootMultiplicity_eq_zero
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr (clear j kj)
  rw[tp,mul_zero,pow_zero,one_mul] at b
  exact b
include NL in
theorem paint44 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (kj:2≤ D.k j) {d:ℕ} {u:BiPoly L}
  (fac:Push.chart W₀ H₀ h₀ (some (point j))=C (X^d)*u) (lo:0< d):
  let x:=some (point j)
  Nonempty (Paint (up W₀ t.P t.Q x) (dn t.Q x)
   (wage t.P t.Q (target D) (marksLow D T) x) u (ι (D.y j)) d):=by
  intro x
  obtain ⟨r,er⟩:=Nat.exists_eq_succ_of_ne_zero lo.ne'
  subst d
  obtain ⟨f₀,fn,fd,fc,fr,fl,y,yp⟩:=t.geometry NL clear j kj fac
  refine ⟨⟨y,f₀,fn,fd,fc,(fun c=>fr (by omega)),(fun c=>fl (by omega)),yp,?_⟩⟩
  intro i
  simpa only [x,up,dn,uni,taylor_eval,zero_add] using t.fees51 j kj i
end
end Survey
end Field44
end
end Family47
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
noncomputable section
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end Survey
end
end Field44
end
end Family47
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
end Survey
section
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
theorem refl_le (ct:ChartNative47 D)
  (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
  (i:Fin 3) (z:D.gj i≠0):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
  have n:(h₀).coeff (2*i.val)≠0:=by
   rw[coeff_map,f1_coeff_even]
   exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr z
  have l:=(capNative51 ct ix).2.2.1 (2*i.val) n
  change ((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀≤ H₀ at l
  have hc:=((C_dvd_iff_dvd_coeff _ _).mp div) (2*i.val)
  rw[coeChart] at hc
  let d:ℕ:=H₀-2*i.val*W₀
  have a:((h₀).coeff (2*i.val)).natDegree≤ d:=Nat.le_sub_of_add_le l
  have v:c≤ rootMultiplicity 0 (uni d ((h₀).coeff (2*i.val)) none):=by
   rw[le_rootMultiplicity_iff (uni_ne n d none),C_0,sub_zero];exact hc
  rw[uni,reflection_order _ _ n a] at v
  have r:((h₀).coeff (2*i.val)).natDegree+2*i.val*W₀+c≤ H₀:=by unfold d at a v;omega
  rwa [coeff_map,f1_coeff_even,coe_mapRingHom,natDegree_map] at r
theorem upper_inc (ct:ChartNative47 D)
  (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ none)
  (i:Fin 3):
  (D.gj i).natDegree+2*i.val*(1048575+ix)+c≤4*(1048575+ix)+cost D:=by
  by_cases n:D.gj i=0
  ·have d:=refl_le ct div 2 D.g2_ne_zero
   rw[n,natDegree_zero]
   fin_cases i<;>norm_num at d ⊢<;> omega
  exact refl_le ct div i n
end
section
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
theorem divides_h (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
  (i:Fin 3):(X-C x)^c∣μ (D.gj i):=by
  have b:=(C_dvd_iff_dvd_coeff _ _).mp div (2*i.val)
  rw[coeChart,uni,coeff_map,f1_coeff_even] at b
  exact (taylor_power_dvd _ _ _).mp b
theorem vanDiv {x:L} {p q:K[X]} (a:zmap x p=0) (h:p∣q):zmap x q=0:=by
  obtain ⟨r,rfl⟩:=h
  rw[map_mul,a,zero_mul]
theorem smallT (ct:ChartNative47 D) (tp:TInput47 D T)
  (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
  (z:zmap x T=0):c≤ ordK(x,T):=by
  obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
  have tn:μ T≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr tp.tn
  have pos:0< ordK(x,T):=(rootMultiplicity_pos tn).mpr z
  by_contra! h
  have l:(X-C x)^2∣μ (D.gj 0):=(pow_dvd_pow _ (by omega:2≤ c)).trans (divides_h x div 0)
  have nz:zmap x (D.gj 0).derivative≠0:=by
   refine primitive_at ct x ?_ ?_ (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans l)) ?_ ?_
     (vanDiv z m1) (vanDiv z ((dvd_pow_self _ (by decide:3≠0)).trans m2))
   ·rw[ea,map_mul,map_pow,z];simp
   ·rw[eb,map_mul,map_pow,z];simp
   ·rw[ea,derivative_mul,derivative_fourth,zero_mul,zero_add,map_mul,map_pow,z];simp
   ·rw[eb,derivative_mul,derivative_square,zero_mul,zero_add,map_mul,map_pow,z];simp
  apply nz
  change eval x ((D.gj 0).derivative.map ι)=0
  rw[←derivative_map]
  obtain ⟨v,k⟩:=l
  change (D.gj 0).map ι=_ at k
  rw[k,derivative_mul,derivative_square,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self]
  simp
theorem smallR {r U:K[X]} (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
  (z:zmap x r=0):c≤ ordK(x,U):=by
  obtain ⟨V,eq,cp⟩:=aux
  have n:μ (D.gj 2)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr D.g2_ne_zero
  have e:=(le_rootMultiplicity_iff n).mpr (divides_h x div 2)
  have vn:(μ V).eval x≠0:=((zcop _ _).mp cp x).resolve_left (not_not.mpr z)
  rw[eq,map_mul] at n e
  rwa [rootMultiplicity_mul n,rootMultiplicity_eq_zero vn,add_zero] at e
end
end
end Field44
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlockDarbouxVertEarth51
