import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeLedger50
set_option autoImplicit false
section
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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
    rw [add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
      jet s 2 0,jet s 2 1,jet s 1 0]
    ring
  have en:planeMap (delta s)≠0:=fun v=>delta_nonzero s
    ((IsFractionRing.injective K[X] RatK) (by simpa using v))
  have em:planeMap M=planeMap L₁*(planeValue s)^2:=by
    change _=_*(planeMap s.R/planeMap (delta s))^2
    rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ en),←map_pow,←map_pow,
      ←map_mul,←map_mul,e,mul_comm]
  have eL:L₁=(p^2+q*r)^2:=by unfold L₁ base;rw [hp,hq,hr,add_pow_char _ _ 2,mul_pow]
  have res:=mapped_native_resultant s (planeMap p) (planeMap q) (planeMap r) 1 (planeMap (p^2+q*r))
    (by rw [hp,map_pow]) (by rw [hq,map_pow]) (by rw [hr,map_pow])
    (by rw [one_pow,one_mul,map_add,map_pow,map_mul])
  rw [(mapped_native_contact_forms s).1] at res
  simp only [quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow,one_pow,mul_one] at res
  change D.ResY=D.gj 2*M^2+D.gj 1*M*L₁+D.gj 0*L₁^2
  apply (IsFractionRing.injective K[X] RatK)
  change planeMap D.ResY=planeMap _
  simp only [map_add,map_mul,map_pow,em,eL] at res ⊢
  rw [res]
  ring

theorem mix_unit50 {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
    (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
    t∣mix A B F (t*l) m n:=by
  obtain ⟨U,pu⟩:=pm
  obtain ⟨V,pv⟩:=pn
  obtain ⟨Z₀,hz⟩:=pz
  have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
  have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
  have num:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
  have cy:IsCoprime t (H^2):=cp.pow_right
  apply cy.dvd_of_dvd_mul_left
  rw [num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
    t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
    show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
  refine ⟨t*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
    L*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
  linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])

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
    t^19*h^6 ∣ a*M^2+b*M*L₁+c*L₁^2:=by
  dsimp only
  rw [mix_pow,base_pow]
  have hn:=ne_zero_of_dvd_ne_zero tn ht
  obtain ⟨v,hv⟩:=ht
  have vt:v∣t:=⟨h,by rw [hv,mul_comm]⟩
  have vn:=ne_zero_of_dvd_ne_zero tn vt
  have cv:=cp.of_isCoprime_of_dvd_left vt
  have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative):
      v^2∣(v*H*X₀).derivative:=by
    rw [show t*H*(h*X₀)=h^2*(v*H*X₀) by rw [hv];ring,
      derivative_mul,derivative_square,zero_mul,zero_add,hv,mul_pow] at p
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
  have db:=jet_base50 vn cv (cut A pa) (cut B pb) (cut F pc)
  rw [mul_left_comm L₀ h] at pm pn pz
  obtain ⟨m₀,hm,pm₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
  obtain ⟨n₀,hn₀,pn₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
  rw [hv] at pz
  have dm:=jet_mix50 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
    pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
  have dw:=mix_unit50 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
    pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
  let M:=mix A B F (v*l) m₀ n₀
  let L₁:=base A B F
  have div:v^3∣A*M^2+B*M*L₁+F*L₁^2:=by
    rw [pow_succ v 2,pow_two M,←mul_assoc A]
    exact dvd_add (dvd_add (mul_dvd_mul dm dw)
      (by rw [mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right dw _)))
        (by rw [pow_two L₁];exact dvd_mul_of_dvd_right (mul_dvd_mul db ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
  obtain ⟨W,hw⟩:=div
  refine ⟨W,?_⟩
  rw [hm,hn₀,hv,mix_scale50]
  unfold M L₁ at hw
  linear_combination h^25*v^16*hw

theorem t_resultant50 (s:KerD45Syzygy D) (n:Projective47.Normal D t) (jet:Jet50 D t):
    t^19*n.G^6∣D.ResY:=by
  obtain ⟨A,B,m,N,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=jet
  have h1:A=n.G*n.A:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (ha.symm.trans n.a)
  have h2:B=n.G*n.B:=mul_left_cancel₀ (pow_ne_zero _ n.tn) (hb.symm.trans n.b)
  rw [formula50 s]
  rw [n.a,n.b,n.c,em,en]
  rw [h1] at pa pz
  rw [h2] at pb pn
  rw [n.c] at pc pm
  exact res_power50 _ _ _ _ _ _ _ _ _ _ n.tn n.gt cH pa pb pc pm pn pz

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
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
