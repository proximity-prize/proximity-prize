import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
namespace Stamp
variable (p q:Stamp K)
def bend (c:K[X]) (t:ℕ):Stamp K where
 P:=p.P
 depth:=p.depth
 mass:=p.mass
 t:=t
 r:=p.r
 G:=p.G+(C c)^2*p.W
 W:=p.W
omit [CharP K 2] in
theorem bendZero (t:ℕ) (e:t=p.t):p.bend 0 t=p:=by
 simp[bend,e]
theorem bendLink {c:K[X]} (sz:X^3∣c)
  (a:p.link q) (le:p.t≤3+p.r) (t:ℕ):(p.bend c p.t).link (q.bend c t):=by
 refine ⟨a.step,a.share,?_,a.dw,?_,a.sw⟩
 ·have h:sees q.P p.depth 3 ((C c)^2):=by
   have u:order q.P p.depth 3 (C c):=by
    obtain ⟨z,e⟩:=sz
    rw[order,chartApply,C_comp,e,map_mul]
    exact dvd_mul_right _ _
   simpa only [sees,Nat.mul_comm 2] using u.pow 2
  have q0:=a.dg.add ((h.mul a.dw).weaken le)
  simp only[bend]
  rw[add_add_add_comm,←mul_add]
  exact q0
 obtain ⟨U,hu⟩:=a.sg
 obtain ⟨V,hv⟩:=a.sw
 refine ⟨U+C c*V,?_⟩
 simp only[bend,hu,hv,CharTwo.add_sq,mul_pow]
theorem bendRoot {c:K[X]} (sz:X^3∣c)
  (a:(empty K).link p) (t:ℕ):(empty K).link (p.bend c t):=by
 have v:=(empty K).bendLink p sz a (by simp[empty]) t
 simpa only [empty,bend,mul_zero,add_zero] using v
end Stamp
section
def Stamp.hit (s:Stamp K) (h f H:BiPoly K) (d:Hasse E) (y:E):=
 high s.depth (y-φ s.P)∧high (2*s.r) (V(y) (R51 h f)+V(y) s.W) ∧
 high (2*s.t) (value51 h f d y+V(y) (H*R51 h f)+V(y) s.G)
def altered (mode:Bool) (h:BiPoly K) (c:K[X]):=tiltAt mode h+(C c)^2
namespace Patch
variable (p:Patch h f) (y:FractionRing K[X])
theorem alterEq (s:Stamp K) (c:K[X]) (mode:Bool) (t:ℕ):
  V(y) (altered mode h c*R51 h f)+V(y) (s.bend c t).G =
   V(y) (tiltAt mode h*R51 h f)+V(y) s.G+(φ c)^2*(V(y) (R51 h f)+V(y) s.W):=by
 simp only[altered,Stamp.bend,map_add,map_mul,map_pow]
 rw[show V(y) (C c)=φ c from eval₂_C φ y]
 ring
include N in
theorem hit (p₀:Plane51 h f) (mode:Bool) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P)):
  (p.stamp mode mass).hit h f (tiltAt mode h) d y:=
 ⟨hy,p.marks N p₀ mode y dy hy⟩
include N in
theorem shiftedHit (p₀:Plane51 h f) (mode:Bool) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
  {c:K[X]} (sz:high 3 (φ c))
  (le:tStep mode p.depth p.height≤3+rRate p.depth p.height):
  let s:=p.stamp mode mass
  (s.bend c s.t).hit h f (altered mode h c) d y:=by
 let s:=p.stamp mode mass
 have v:s.hit h f (tiltAt mode h) d y:=p.hit N y p₀ mode mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,alterEq,←add_assoc,←add_assoc]
 exact v.2.2.add (((sz.pow 2).mul v.2.1).down (show 2*s.t≤3*2+2*s.r from by
  change 2*tStep mode p.depth p.height≤3*2+2*rRate p.depth p.height;omega))
include N in
theorem peakHit (p₀:Plane51 h f) (mass:ℕ)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high p.depth (y-φ p.P))
  {c:K[X]} (sz:high 3 (φ c))
  (le:3=rRate p.depth p.height)
  (good:high 5 (V(y) h+φ (X:K[X])*φ c)):
  ((p.stamp true mass).bend c 7).hit h f (altered true h c) d y:=by
 let s:=p.stamp true mass
 have v:s.hit h f (tiltAt true h) d y:=p.hit N y p₀ true mass dy hy
 refine ⟨hy,v.2.1,?_⟩
 rw[add_assoc,alterEq,←add_assoc,←add_assoc]
 have rv:high 6 (V(y) (R51 h f)+V(y) (p.W^2)):=by
  have e:=v.2.1
  change high (2*rRate p.depth p.height) _ at e
  rw[←le] at e
  exact e
 rw[show (p.stamp true mass).G=shiftAt true h f p.W from rfl,alignEq N p₀ dy]
 exact high.seven N good rv sz
end Patch
end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
def Tall (r b T:K[X]) (mr mb D s:ℕ) (v:E):Prop:=
 ∃G:K[X],(G≠0→ G.natDegree+s≤ D)∧T^2∣G∧φ G*φ r^(2*mr)=φ b^(2*mb)*v
variable {r b T:K[X]} {mr mb D s:ℕ} {v v':FractionRing K[X]}
omit [CharP K 2] in
theorem Tall.zero:Tall r b T mr mb D s 0:=
 ⟨0,by simp,dvd_zero _,by rw[map_zero,zero_mul,mul_zero]⟩
omit [CharP K 2] in
theorem Tall.add (u:Tall r b T mr mb D s v) (w:Tall r b T mr mb D s v'):
  Tall r b T mr mb D s (v+v'):=by
  obtain ⟨g,gs,gd,ge⟩:=u
  obtain ⟨h,hs,hd,he⟩:=w
  refine ⟨g+h,?_,dvd_add gd hd,by rw[map_add,add_mul,ge,he,mul_add]⟩
  by_cases n:g=0
  ·rw[n,zero_add];exact hs
  by_cases m:h=0
  ·rw[m,add_zero];exact gs
  intro _
  have t:=natDegree_add_le g h
  have:=gs n;have:=hs m;omega
omit [CharP K 2] in
theorem Tall.mul (u:Tall r b T mr mb D s v) (a:K):
  Tall r b T mr mb D s (φ (C a)*v):=by
  obtain ⟨g,gs,gd,ge⟩:=u
  refine ⟨C a*g,?_,dvd_mul_of_dvd_right gd _,by rw[map_mul,mul_assoc,ge,mul_left_comm]⟩
  intro ng
  have t:=natDegree_mul_le (p:=C a) (q:=g)
  rw[natDegree_C] at t
  have:=gs (right_ne_zero_of_mul ng)
  omega
omit [CharP K 2] in
theorem Across.projectTall {p:L→ₗ[K]K} {x:FractionRing L[X]} (a:Across p x v)
  (rn:r≠0) (t:Tall (μ r) (μ b) (μ T) mr mb D s x):Tall r b T mr mb D s v:=by
  obtain ⟨g,gs,gd,ge⟩:=t
  have n:φ r≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn
  have nz:ψ (μ r) ≠0:=by rw[←liftRat_map];exact (_root_.map_ne_zero _).mpr n
  have s:=a.scale (φ b^(2*mb)/φ r^(2*mr))
  rw[map_div₀,map_pow,map_pow,liftRat_map,liftRat_map,div_mul_eq_mul_div,←ge,
   mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at s
  refine ⟨shadow p g,?_,shadow_dvd p (by rw[map_pow];exact gd),?_⟩
  ·intro ng
   have t:(shadow p g).natDegree≤ g.natDegree:=by
    rw[natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw[shadow_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]
   have:=gs (by rintro rfl;rw[shadow_zero] at ng;contradiction)
   omega
  rw[s.recover,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero _ n)]
omit [CharP K 2] in
theorem Tall.vanish (bn:b≠0)
  (room:D<2*T.natDegree+s) (c:Tall r b T mr mb D s v):v=0:=by
  obtain ⟨G,gd,hd,ge⟩:=c
  have gn:G=0:=by
   by_contra ng
   have:=gd ng
   have e:=natDegree_le_of_dvd hd ng
   rw[natDegree_pow] at e
   omega
  have n:φ b≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr bn
  rw[gn,map_zero,zero_mul] at ge
  exact (mul_eq_zero.mp ge.symm).resolve_left (pow_ne_zero _ n)
omit [CharP K 2] in
theorem Tall.pay {A:Type} {f:A→ E} (rn:r≠0) (bn:b≠0)
  (tn:T≠0) {k:ℕ} (kp:0< k) (room:D<2*(k+T.natDegree)+s)
  (c:∀a,Tall r b T mr mb D s (f a)):paid k f:=by
  let R:=r^mr
  have nz:R≠0:=pow_ne_zero _ rn
  refine ⟨b^mb,T*R,pow_ne_zero _ bn,mul_ne_zero tn nz,fun a=>?_⟩
  obtain ⟨G,gd,hd,ge⟩:=c a
  refine ⟨G*R^2,?_,?_,?_⟩
  ·by_cases gn:G=0
   ·rw[gn,zero_mul,natDegree_zero];omega
   have:=gd gn
   have h:=natDegree_mul_le (p:=G) (q:=R^2)
   rw[natDegree_pow] at h
   rw[natDegree_mul tn nz]
   omega
  ·rw[mul_pow];exact mul_dvd_mul hd dvd_rfl
  ·unfold R
   rw[map_mul,map_pow,map_pow,map_pow,←pow_mul,←pow_mul,
     mul_comm mr,mul_comm mb]
   exact ge
end Move51
end Sections51
end
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace Move51
open Module
variable {L:Type} [Field L] [Algebra K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "φ("y")" => eval₂RingHom (algebraMap K[X] E) y
local notation "ψ("y")" => eval₂RingHom (algebraMap L[X] EL) y
local notation "σ" => liftRat K L
variable [CharP L 2]
namespace Layout
variable (q:Layout) (p:L→ₗ[K]K) (r m:K[X]) (a:q.space L)
variable (y z:FractionRing K[X]) (h f:BiPoly K)
def tallConstraints (q:Layout) (D:ℕ) (s:Fin 3→ℕ) (h f:BiPoly K) (r m b T₀ T₁ T₂:K[X]) (y z:E) (a:q.space K):=
 let F:=q.family h f r m
 Tall r b T₀ q.M q.M D (s 0) (F.out y z a) ∧
 Tall r b T₁ (q.M-6) (q.M-8) D (s 1) (F.one y z a) ∧
 Tall r b T₂ (q.M-12) (q.M-16) D (s 2) (F.two y z a)
variable (b T₀ T₁ T₂:K[X]) (D:ℕ) (s:Fin 3→ℕ)
theorem tallDescent (rn:r≠0)
  (ht:q.tallConstraints D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁) (μ T₂)
    (σ y) (σ z) a):
  q.tallConstraints D s h f r m b T₀ T₁ T₂ y z (q.projSpace p a):=by
  have e:=q.across_combined p r m a y h f 0
  have c:=q.across_combined p r m a y h f 1
  have v:=q.across_combined p r m a y h f 2
  have t:=q.across_combined p r m a y h f 3
  have a2:=t.times (z^2)
  have b2:=v.times (z^2)
  have a3:=t.times (z^3)
  have a4:=(q.across_combined p r m a y h f 4).times (z^4)
  rw[map_pow] at a2 b2 a3 a4
  exact ⟨((((a3.add b2).add (c.times z)).add e).add a4).projectTall rn ht.1,
   (c.add a2).projectTall rn ht.2.1,(v.add (t.times z)).projectTall rn ht.2.2⟩
theorem projSub_tall (rn:r≠0) (U:Submodule L (q.space L))
  (ok:∀a∈U,q.tallConstraints D s (h.map μ) (f.map μ) (μ r) (μ m) (μ b) (μ T₀) (μ T₁) (μ T₂)
    (σ y) (σ z) a):
  ∀u∈q.projSub U,q.tallConstraints D s h f r m b T₀ T₁ T₂ y z u:=by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx=>
   obtain ⟨a,ha,p,rfl⟩:=hx
   exact q.tallDescent p r m a y z h f b T₀ T₁ T₂ D s rn (ok a ha)
  | zero=>
   simp only[tallConstraints,Five60.out,Five60.one,Five60.two,map_zero,zero_mul,add_zero]
   exact ⟨Tall.zero,Tall.zero,Tall.zero⟩
  | add x w _ _ hx hw=>
   unfold tallConstraints at *
   simp only[Five60.out,Five60.one,Five60.two,map_add,add_mul] at *
   refine ⟨?_,?_,?_⟩
   ·convert hx.1.add hw.1 using 1;ring
   ·convert hx.2.1.add hw.2.1 using 1;ring
   ·convert hx.2.2.add hw.2.2 using 1;ring
  | smul a x _ hx=>
   unfold tallConstraints at *
   simp only[Five60.out,Five60.one,Five60.two,map_smul,Move51.mulScalar,map_mul,evC,mul_assoc,←mul_add] at *
   exact ⟨hx.1.mul _,hx.2.1.mul _,hx.2.2.mul _⟩
end Layout
end Move51
end Sections51
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace Move51
variable {h f:BiPoly K}
section
omit [CharP K 2] in
theorem dx_le (A:BiPoly K):(dXBi A).natDegree≤ A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[coeff_dXBi,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem dxx_le (A:BiPoly K):(Hxx51 A).natDegree≤ A.natDegree:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[coeff_Hxx51,coeff_eq_zero_of_natDegree_lt hj,map_zero]
theorem R_le (hd:h.natDegree≤4) (fd:f.natDegree≤5):
  (R51 h f).natDegree≤5:=by
 have xs:(X:BiPoly K).natDegree≤1:=natDegree_X.le
 have f1:(X*dXBi h).natDegree≤5:=
  natDegree_mul_le.trans (Nat.add_le_add xs ((dx_le h).trans hd))
 have f2:(X*h).natDegree≤5:=natDegree_mul_le.trans (Nat.add_le_add xs hd)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le fd f1))) f2)
theorem S_le (hd:h.natDegree≤4) (fd:f.natDegree≤5):
  (S51 h f).natDegree≤13:=by
 let A:=R51 h f
 have a:A.natDegree≤5:=R_le hd fd
 have s1:(h^2*Hxx51 A).natDegree≤13:=
   natDegree_mul_le.trans (Nat.add_le_add (by rw[natDegree_pow];omega:(h^2).natDegree≤8)
   ((dxx_le A).trans a))
 have s2:(h*f*dXBi A.derivative).natDegree≤13:=by
  have d:=(dx_le A.derivative).trans (natDegree_derivative_le A)
  have m:=natDegree_mul_le (p:=h) (q:=f)
  exact natDegree_mul_le.trans (by omega)
 have s3:(f^2*hasseDeriv 2 A).natDegree≤13:=by
  have d:=natDegree_hasseDeriv_le A 2
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have s4:((dXBi h)^2*A).natDegree≤13:=by
  have d:=dx_le h
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le s1 s2)) s3)) s4)
namespace Layout
variable (b:Layout)
variable (r μ:K[X]) (u:b.space K)
private theorem unique (p:Plane51 h f) (hn:h≠0) (rn:r≠0) (j:Fin 5)
  (e:b.combined h f r μ j u=0): ∀k,u j k=0:=by
 change b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u=0 at e
 have y:=congrArg derivative e
 rw[derivative_add,derivative_mul,(b.clean _ _ _ _ _).2,(b.clean _ _ _ _ _).2,
  (grad p).2,mul_zero,add_zero,zero_add,map_zero] at y
 have v:=(mul_eq_zero.mp y).resolve_left hn
 rw[v,mul_zero,add_zero] at e
 intro k
 fin_cases k
 ·exact b.inject _ _ rn _ _ u e
 ·exact b.inject _ _ rn _ _ u v
theorem faithful (p:Plane51 h f) (hn:h≠0) (rn:r≠0):(b.family h f r μ).faithful:=by
 intro u e3 e2 e1 e0 e4
 funext j k
 fin_cases j
 ·exact b.unique r μ u p hn rn _ e0 k
 ·exact b.unique r μ u p hn rn _ e1 k
 ·exact b.unique r μ u p hn rn _ e2 k
 ·exact b.unique r μ u p hn rn _ e3 k
 ·exact b.unique r μ u p hn rn _ e4 k
private theorem combD (p:Plane51 h f) (j:Fin 5):
  D51 h f (b.combined h f r μ j u)=0:=by
 change D51 h f (b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u)=0
 simp only[D51,dXBi_add,dXBi_mul,derivative_add,derivative_mul,(grad p).1,(grad p).2,
   (b.clean _ _ _ _ _).1,(b.clean _ _ _ _ _).2,mul_zero,add_zero,zero_add]
 rw[mul_left_comm h f,CharTwo.add_self_eq_zero]
theorem flat (p:Plane51 h f):(b.family h f r μ).flat h f:=
 fun u=>⟨b.combD r μ u p 3,b.combD r μ u p 2,b.combD r μ u p 1⟩
def col (j:Fin 5):=max (2*b.n j 0) (5+2*b.n j 1)
def i:=b.col 3
def l:=max (b.col 2) (b.i+13)
def ceiling:=max (b.col 4+52) (max (max (b.col 0) (b.col 1+13)) (max (b.col 2+26) (b.i+39)))
variable (hd:h.natDegree≤4) (fd:f.natDegree≤5)
include hd fd
theorem colDeg (j:Fin 5):(b.combined h f r μ j u).natDegree≤b.col j:=
 (natDegree_add_le _ _).trans (max_le_max (b.deg r μ j 0 u)
  (natDegree_mul_le.trans (Nat.add_le_add (R_le hd fd) (b.deg r μ j 1 u))))
theorem ac:((b.family h f r μ).a u).natDegree≤ b.i:=
 b.colDeg r μ u hd fd 3
theorem bc:((b.family h f r μ).shift (S51 h f) u).b.natDegree≤ b.l:=
 (natDegree_add_le _ _).trans (max_le_max (b.colDeg r μ u hd fd 2)
  (natDegree_mul_le.trans (Nat.add_le_add (b.ac r μ u hd fd) (S_le hd fd))))
theorem tc:((b.family h f r μ).shift (S51 h f) u).cap b.ceiling:=by
 have a:=b.ac r μ u hd fd
 have b2:=b.bc r μ u hd fd
 have c:=b.colDeg r μ u hd fd 1
 have d0:=b.colDeg r μ u hd fd 0
 have d2:=b.colDeg r μ u hd fd 2
 have s:=S_le hd fd
 have s2:(S51 h f^2).natDegree≤26:=by rw[natDegree_pow];omega
 have s3:(S51 h f^3).natDegree≤39:=by rw[natDegree_pow];omega
 have d4:=b.colDeg r μ u hd fd 4
 have s4:(S51 h f^4).natDegree≤52:=by rw[natDegree_pow];omega
 unfold ceiling
 unfold l at b2
 refine ⟨a.trans (by omega),b2.trans (by omega),?_,?_,d4.trans (by omega)⟩
 ·exact (natDegree_add_le _ _).trans (max_le
   (c.trans (by omega)) ((natDegree_mul_le.trans (Nat.add_le_add a s2)).trans (by omega)))
 ·have H0:=(natDegree_add_le _ _).trans (max_le_max d0
   (natDegree_mul_le.trans (Nat.add_le_add c s)))
  have H1:=(natDegree_add_le _ _).trans (max_le_max H0
   (natDegree_mul_le.trans (Nat.add_le_add d2 s2)))
  have H2:=(natDegree_add_le _ _).trans (max_le_max H1
   (natDegree_mul_le.trans (Nat.add_le_add a s3)))
  exact (natDegree_add_le _ _).trans (max_le (H2.trans (by omega))
    ((natDegree_mul_le.trans (Nat.add_le_add d4 s4)).trans (by omega)))
end Layout
end
namespace Layout
variable (b:Layout)
variable (r μ:K[X]) (u:b.space K)
theorem cc (hd:h.natDegree≤4) (fd:f.natDegree≤5) (ic:b.i≤82) (yc:b.col 1≤110):
  ((b.family h f r μ).shift (S51 h f) u).c.natDegree≤110:=by
 have a:=b.ac r μ u hd fd
 have c:=b.colDeg r μ u hd fd 1
 have s:=S_le hd fd
 have s2:(S51 h f^2).natDegree≤26:=by rw[natDegree_pow];omega
 exact (natDegree_add_le _ _).trans (max_le
   (c.trans (by omega)) ((natDegree_mul_le.trans (Nat.add_le_add a s2)).trans (by omega)))
