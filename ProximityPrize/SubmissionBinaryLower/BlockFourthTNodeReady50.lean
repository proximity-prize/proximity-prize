import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.FlexActive60
set_option linter.all false

set_option Elab.async false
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
  (d:r^12*U^3∣f.E*f.C0^2):
  12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤(f.E.natDegree:ℤ)+2*f.C0.natDegree:=by
 obtain ⟨A,at',ae,vd⟩:=nodeSummed f fc tp jet ct nodes
 let h:=EuclideanDomain.gcd t (D.gj 0)
 have ht:h∣t:=EuclideanDomain.gcd_dvd_left _ _
 have p:=clear_peak r cp
 have q:=clear_peak t (clear_high tp)
 have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
 have r1:IsCoprime (r^12*U^3) t:=rt.pow_left.mul_left
  (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
 have r2:IsCoprime (r^12*U^3) (t^18*h^5*(loc A)^5):=
  (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right (r1.of_isCoprime_of_dvd_right at').pow_right
 have r3:IsCoprime (r^12*U^3*(t^18*h^5*(loc A)^5)) (loc (peaks D)):=
  (p.pow_left.mul_left (p.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
   ((q.pow_left.mul_left (q.of_isCoprime_of_dvd_left ht).pow_left).mul_left (q.of_isCoprime_of_dvd_left at').pow_left)
 have div:=r3.pow_right.mul_dvd (r2.mul_dvd d vd) (peaks_both f)
 have fee:=natDegree_le_of_dvd div (mul_ne_zero f.en (pow_ne_zero _ f.cn))
 have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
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
  (d:r^12*U^3∣f.E*f.C0^2) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix):
  12*(r.natDegree:ℤ)+3*U.natDegree+18*t.natDegree+18*ix+2*HeightSlack47 D ix+11*D.n3+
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
