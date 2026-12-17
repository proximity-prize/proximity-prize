import ProximityPrize.SubmissionBinaryLower.BlockDarbouxChart51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTagQuad51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxOrdersValue51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPay51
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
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
section
open Module Anchor47

theorem tagH51 (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
    E(u.tag47 y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
  let D:=(x.d u.z u.hz.mem).D
  have n:=w.fn y (u.good y hy).mem
  change graph w y≠0 at n
  rw [formGraph p w (u.good y hy).mem] at n
  have h:liftH D (u.numer y) (u.denom y)≠0:=by
    rw [u.hu_four x hy]
    exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
  have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
  rw [(hom51 D _ _ _ (u.tagEq51 hy)).1] at k
  exact right_ne_zero_of_mul k

end
section
open Module

include N in
theorem tagFour51 (x:Pin f w g P Az)
    {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {n l i k k₂:ℕ} (U:Finset K) (sub:U⊆u.V)
    (many:2*(40*n+315)<(U.image u.tag47).card) (extra:l+4*n<(U.image u.tag47).card)
    (il:i≤ l) (F:Four K M) (inj:F.faithful)
    (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
    (tc:let D:=(x.d u.z u.hz.mem).D
        ∀a,(F.shift (S51 D.f1 D.f0) a).cap n)
    (ac:∀a,(F.a a).natDegree≤ i)
    (bc:let D:=(x.d u.z u.hz.mem).D
        ∀a,(F.shift (S51 D.f1 D.f0) a).b.natDegree≤ l)
    (kp:0< k) (jp:0< k₂)
    (ok:let D:=(x.d u.z u.hz.mem).D
        ∀y∈U,let r:=u.tag47 y
             let z:=value51 D.f1 D.f0 d r
             (∀a,F.out r z a=0)∧paid k (F.one r z)∧paid k₂ (F.two r z))
    (room:(l+1)*k+(i+1)*k₂< finrank K M):
    let D:=(x.d u.z u.hz.mem).D
    ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤2*T.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g (10*n+60) T:=by
  let D:=(x.d u.z u.hz.mem).D
  have hn:D.f1≠0:=by
    intro e
    have hy:=D.f1_natDegree_eq
    rw [e,natDegree_zero] at hy
    contradiction
  refine extractFour N (nativePlane51 D) hn (fun a=>(derivative_eq_zero_iff_sq a).mp)
    (D.f1_natDegree_eq.trans_le (by decide:4≤5)) D.f0_natDegree_le (U.image u.tag47) many
    extra il ?_ ?_ F inj flat ?_ tc ac bc kp jp ?_ ?_ room
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact u.tagD51 N x (sub hz)
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact u.tagH51 x (sub hz)
  · intro a y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact (ok z hz).1 a
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact (ok z hz).2.1
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact (ok z hz).2.2
end
section
open Module

include N in
theorem tagSharp51 (x:Pin f w g P Az)
    {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {n l i k k₂:ℕ} (U:Finset K) (sub:U⊆u.V)
    (many:10648<(U.image u.tag47).card) (extra:l+4*n<(U.image u.tag47).card)
    (il:i≤ l) (F:Four K M) (inj:F.faithful)
    (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
    (tc:let D:=(x.d u.z u.hz.mem).D
        ∀a,(F.shift (S51 D.f1 D.f0) a).cap n)
    (ac:∀a,(F.a a).natDegree≤ i)
    (bc:let D:=(x.d u.z u.hz.mem).D
        ∀a,(F.shift (S51 D.f1 D.f0) a).b.natDegree≤ l)
    (kp:0< k) (jp:0< k₂)
    (ok:let D:=(x.d u.z u.hz.mem).D
        ∀y∈U,let r:=u.tag47 y
             let z:=value51 D.f1 D.f0 d r
             (∀a,F.out r z a=0)∧paid k (F.one r z)∧paid k₂ (F.two r z))
    (room:(l+1)*k+(i+1)*k₂< finrank K M)
    (nc:n=124) (lc:l≤111)
    (cc:let D:=(x.d u.z u.hz.mem).D
        ∀a,(F.shift (S51 D.f1 D.f0) a).c.natDegree≤111):
    let D:=(x.d u.z u.hz.mem).D
    ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤2*T.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g (10*n+60) T∧g.natDegree≤55∧A.natDegree≤124:=by
  let D:=(x.d u.z u.hz.mem).D
  have m:2*(40*n+315)<(U.image u.tag47).card:=by omega
  obtain ⟨T,ts,tl,A,a,recov⟩:=u.tagFour51 N x U sub m extra il F inj flat tc ac bc kp jp ok room
  haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
  obtain ⟨v,vn⟩:=exists_ne (0:M)
  let Q:=F.shift (S51 D.f1 D.f0) v
  have q:Q.holds D.f1 d T:=by
    apply F.ok
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (ts hy)
    exact (ok z hz).1 v
  have qa:Q.a.natDegree≤111:=(ac v).trans (by omega)
  have qb:Q.b.natDegree≤111:=(bc v).trans lc
  have qc:Q.c.natDegree≤111:=cc v
  have nz:Q.a=0→ Q.b=0→ Q.c=0→ Q.e≠0:=fun za zb zc ze=>vn (F.shiftInj _ inj v za zb zc ze)
  exact ⟨T,ts,tl,A,a,recov,recov.small (by omega) Q q (tc v) qa qb qc nz,
           (recov.boundB (by omega) Q q (tc v) nz).trans nc.le⟩
end
section
open Move51
theorem turnMu51 (rt:IsCoprime (p.r u.z) v.t):
    ∃μ:K[X],μ.natDegree≤(p.r u.z).natDegree ∧
       ∀ y:K,p.r u.z∣u.numer y+μ*u.denom y:=by
   have h:IsCoprime (p.r u.z) p.r₁:=p.cop.add_mul_right_left _
   obtain ⟨μ,md,hd⟩:=remShift (p.r u.z) (p.r₁*v.t) v.V u.hz.rn (h.mul_right rt)
   refine ⟨μ,md,fun y=>?_⟩
   have z:u.numer y+μ*u.denom y=
       p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.r₁*v.t)):=by
     change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
     unfold LinearJet.Pencil.r LinearJet.x
     linear_combination -(C (u.z^q)*μ*p.r₁*v.t)*CharTwo.two_eq_zero (R:=K[X])
   rw [z]
   exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)

theorem numBound51 {y:K} (hy:y∈u.V):
    (u.numer y).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree+Roof47.excess v u.z:=by
  have ud:(v.u u.z y).natDegree≤ v.V.natDegree:=by
    change ((C (u.z^q)+C (y^q))*v.V).natDegree≤_
    rw [←map_add]
    exact natDegree_C_mul_le _ _
  have pd:=w.pd y (u.good y hy).mem
  have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
    (le_refl (w.P y).natDegree))
  unfold numer Roof47.excess
  rw [show wY=1048575 from rfl]
  exact (natDegree_add_le _ _).trans (by omega)

theorem liftBound51 (x:Pin f w g P Az) (safe:Roof47.safe v g u.z)
    {y:K} (hy:y∈u.V):
    let D:=(x.d u.z u.hz.mem).D
    (liftH D (u.numer y) (u.denom y)).natDegree ≤
         4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
  intro D
  obtain ⟨a,b⟩:=safe
  rw [x.a _ u.hz.mem] at a
  rw [x.b _ u.hz.mem] at b
  have t:g.WF-5242874=cost D:=by
    rw [←(x.d u.z u.hz.mem).weight]
    change D.W_F-5242874=D.W_F+1-5242875
    omega
  rw [t] at a b
  have c:=(degABC D).2.2
  have nd:=u.numBound51 hy
  have bd:=u.height47 hy
  have ea:(D.gj 2).natDegree+4*Roof47.excess v u.z≤ cost D:=a
  have eb:(D.gj 1).natDegree+2*Roof47.excess v u.z≤ cost D+2*1048575:=b
  have ec:(D.gj 0).natDegree≤ cost D+4*1048575:=c
  have m1:=natDegree_mul_le (p:=D.gj 2) (q:=u.numer y^4)
  have m2:=natDegree_mul_le (p:=D.gj 1) (q:=u.numer y^2)
  have m3:=natDegree_mul_le (p:=D.gj 1*u.numer y^2) (q:=u.denom y^2)
  have m4:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
  rw [natDegree_pow] at m1 m2 m3 m4
  unfold liftH
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))

theorem depole51 (x:Pin f w g P Az) (safe:Roof47.safe v g u.z)
    {y:K} (hy:y∈u.V):
    let D:=(x.d u.z u.hz.mem).D
    ∃ H:K[X],H.natDegree≤4*1048575+cost D+4*v.t.natDegree ∧
       φ (p.r u.z)^4*φ H=φ (u.denom y)^4*E(u.tag47 y) D.f1:=by
  intro D
  let H:=j.h u.z*v.t^4*p.form y (w.P y) 1
  have he:liftH D (u.numer y) (u.denom y)=(p.r u.z)^4*H:=by
    rw [u.hu_four x hy]
    unfold H
    ring
  refine ⟨H,?_,?_⟩
  · by_cases hn:H=0
    · simp [hn]
    have a:=u.liftBound51 x safe hy
    change (liftH D (u.numer y) (u.denom y)).natDegree ≤
         4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree) at a
    rw [he,natDegree_mul (pow_ne_zero _ u.hz.rn) hn,natDegree_pow] at a
    omega
  · rw [←map_pow,←map_mul,←he]
    exact (hom51 D _ _ _ (u.tagEq51 hy)).1

include N in
theorem travel51 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B):
    let D:=(x.d u.z u.hz.mem).D
    let b:=(p.r u.z).natDegree
    let t:=v.t.natDegree
    let ws:=1048575+b+2*t+Roof47.excess v u.z
    let H:=4*1048575+cost D+4*t
    ∃ μ:K[X],∀ y∈u.V,Nonempty (Move51.Travel51 d D.f1 D.f0 (p.r u.z) μ
       (u.denom y) (u.tag47 y) (b+t) ws (ws+H) (ws+3*H-2)):=by
  intro D b t ws H
  obtain ⟨μ,md,hd⟩:=u.turnMu51 ch.rt
  refine ⟨μ,fun y hy=>?_⟩
  obtain ⟨G,gd,ge⟩:=u.depole51 x ch.safe hy
  have n:=u.numBound51 hy
  have l:=u.hz.rg
  exact travel N (nativePlane51 D) _ _ _ _ _ _ (u.tagD51 N x hy) (u.tagEq51 hy) ge
    u.hz.rn (hd y) (b+t) ws H (u.height47 hy).le (by unfold ws b t;omega)
    (by unfold ws b t;omega) (by unfold ws b t;omega) gd
#print axioms travel51
end
section
open Move51 Module

include N in
theorem tagLayoutSharp51 (x:Pin f w g P Az)
    (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
    {k k₂:ℕ} (U:Finset K) (sub:U⊆u.V)
    (many:10648<(U.image u.tag47).card)
    (extra:b.l+4*b.ceiling<(U.image u.tag47).card)
    (kp:0< k) (jp:0< k₂)
    (ok:let D:=(x.d u.z u.hz.mem).D
        let F:=b.family D.f1 D.f0 (p.r u.z) μ
        ∀y∈U,let r:=u.tag47 y
             let z:=value51 D.f1 D.f0 d r
             (∀a:V,F.out r z a.val=0)∧paid k (fun a:V=>F.one r z a.val) ∧
             paid k₂ (fun a:V=>F.two r z a.val))
    (room:(b.l+1)*k+(b.i+1)*k₂< finrank K V) (nc:b.ceiling=124) (lc:b.l≤111):
    let D:=(x.d u.z u.hz.mem).D
    ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤2*T.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g (10*b.ceiling+60) T∧g.natDegree≤55∧A.natDegree≤124:=by
  let D:=(x.d u.z u.hz.mem).D
  have hn:D.f1≠0:=by
    intro e
    have hy:=D.f1_natDegree_eq
    rw [e,natDegree_zero] at hy
    contradiction
  let F:=b.family D.f1 D.f0 (p.r u.z) μ
  let Fv:Four K V:=
    ⟨F.a.comp V.subtype,F.b.comp V.subtype,F.c.comp V.subtype,F.e.comp V.subtype⟩
  have il:b.i≤ b.l:=by unfold Layout.l;omega
  have n:=nativePlane51 D
  have hd:=D.f1_natDegree_eq.le
  have fd:=D.f0_natDegree_le
  refine u.tagSharp51 N x U sub many extra il Fv ?_ ?_ ?_ ?_ ?_ kp jp ok room nc lc ?_
  · intro a ha hb hc he
    exact Subtype.ext (b.faithful (p.r u.z) μ n hn u.hz.rn a.val ha hb hc he)
  · exact fun a=> b.flat (p.r u.z) μ n a.val
  · exact fun a=> b.tc (p.r u.z) μ a.val hd fd
  · exact fun a=> b.ac (p.r u.z) μ a.val hd fd
  · exact fun a=> b.bc (p.r u.z) μ a.val hd fd

  · exact fun a=> b.cc (p.r u.z) μ a.val hd fd nc.le
#print axioms tagLayoutSharp51
end
section
open Move51

def cancel44 (y:K) (A B:K[X]):=
    ∃ c:K[X],c≠0∧IsCoprime (p.r u.z) c∧u.numer y=c*A∧u.denom y=c*B

theorem cancel_eq44 {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.cancel44 y A B):
    φ A=φ B*u.tag47 y∧B≠0∧A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree:=by
  obtain ⟨c,cn,_,e₁,e₂⟩:=a
  have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr cn
  have e:=u.tagEq51 hy
  rw [e₁,e₂,map_mul,map_mul,mul_assoc] at e
  have bn:=u.dn hy
  rw [e₂] at bn
  refine ⟨mul_left_cancel₀ n e,right_ne_zero_of_mul bn,?_⟩
  have h:=u.height47 hy
  rw [e₂,natDegree_mul cn (right_ne_zero_of_mul bn)] at h
  by_cases an:A=0
  · simp [an]
  have z:=u.numBound51 hy
  rw [e₁,natDegree_mul cn an] at z
  omega

theorem scale44 (x:Pin f w g P Az) (safe:Roof47.safe v g u.z)
    {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.cancel44 y A B):
    let D:=(x.d u.z u.hz.mem).D
    ∃ H:K[X],H.natDegree≤4*1048575+cost D+4*v.t.natDegree ∧
       φ (p.r u.z)^4*φ H=φ B^4*E(u.tag47 y) D.f1:=by
   intro D
   have b:=u.cancel_eq44 hy a
   obtain ⟨c,cn,cp,e₁,e₂⟩:=a
   have e:liftH D (u.numer y) (u.denom y)=c^4*liftH D A B:=by
     rw [e₁,e₂];unfold liftH;ring
   have dv:(p.r u.z)^4∣liftH D A B:=by
     apply (show IsCoprime ((p.r u.z)^4) (c^4) from cp.pow).dvd_of_dvd_mul_left
     rw [←e,u.hu_four x hy]
     exact ⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
   obtain ⟨H,he⟩:=dv
   refine ⟨H,?_,?_⟩
   · by_cases hn:H=0
     · simp [hn]
     have t:(liftH D (u.numer y) (u.denom y)).natDegree ≤
         4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.liftBound51 x safe hy
     rw [e,he,natDegree_mul (pow_ne_zero _ cn) (mul_ne_zero (pow_ne_zero _ u.hz.rn) hn),
       natDegree_mul (pow_ne_zero _ u.hz.rn) hn] at t
     simp only [natDegree_pow] at t
     omega
   · rw [←map_pow,←map_mul,←he]
     exact (hom51 D _ _ _ b.1).1
include N in
theorem travel44 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) (U:Finset K) (sub:U⊆u.V)
    (A E₀:K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E₀ y)):
    let D:=(x.d u.z u.hz.mem).D
    let b:=(p.r u.z).natDegree
    let t:=v.t.natDegree
    let ws:=1048575+b+2*t+Roof47.excess v u.z
    let H:=4*1048575+cost D+4*t
    ∃ μ:K[X],μ.natDegree≤ b ∧ ∀ y∈U,Nonempty (Move51.Travel51 d D.f1 D.f0 (p.r u.z) μ
       (E₀ y) (u.tag47 y) (b+t) ws (ws+H) (ws+3*H-2)):=by
  intro D b t ws H
  obtain ⟨μ,md,hd⟩:=u.turnMu51 ch.rt
  refine ⟨μ,md,fun y yo=>?_⟩
  have hy:=sub yo
  obtain ⟨G,gd,ge⟩:=u.scale44 x ch.safe hy (divs y yo)
  have e:=u.cancel_eq44 hy (divs y yo)
  obtain ⟨c,cn,cp,ea,eb⟩:=divs y yo
  have n:=e.2.2
  have d₀:=u.height47 hy
  rw [eb,natDegree_mul cn e.2.1] at d₀
  have dv:p.r u.z∣A y+μ*E₀ y:=by
    apply cp.dvd_of_dvd_mul_left
    rw [mul_add,mul_left_comm c μ,←ea,←eb]
    exact hd y
  have l:=u.hz.rg
  exact travel N (nativePlane51 D) _ _ _ _ _ _ (u.tagD51 N x hy) e.1 ge
    u.hz.rn dv (b+t) ws H (by unfold b t;omega) (by unfold ws b t;omega)
    (by unfold ws b t;omega) (by unfold ws b t;omega) gd
#print axioms travel44
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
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
set_option maxHeartbeats 420000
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
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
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
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:Hasse (FractionRing L[X])}
variable (N':Native (F:=L) dL)
variable {I₀ I₁ J₀ J₁:Type}

section
include N N' in
theorem tagOffer44 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
    (U:Finset K) (sub:U⊆u.V) (many:10648<(U.image u.tag47).card)
    (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y))
    (den:∀y∈U,v.t∣E' y)
    (δ:ℕ) (h' f':BiPoly L)
    (view:let D:=(x.d u.z u.hz.mem).D
          let a:=mapRingHom (algebraMap K L)
          View (1048575+Roof47.excess v u.z) (4*1048575+cost D+δ)
             (D.f1.map a) (D.f0.map a) h' f')
    (bw:(p.r u.z).natDegree≤1048575+Roof47.excess v u.z)
    (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (S₀ T:ℕ) (st:2*T≤ S₀)
    (offer:PoleOffer44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
      v.t.natDegree (Roof47.excess v u.z) S₀ T (F.cost+R.cost))
    (ok:let D:=(x.d u.z u.hz.mem).D
          ∀y∈U,earns44 F R D.f1 D.f0 h' f' (p.r u.z*v.t) (E' y) dL (u.tag47 y)
              (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree δ S₀ T):
    let D:=(x.d u.z u.hz.mem).D
    ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤2*V.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤55∧A.natDegree≤124:=by
   intro D
   obtain ⟨Q,k,j,ws,dd,rr,ww,mm,ce,iq,lq,kp,jp,p₀,p₁,p₂,rk⟩:=offer
   obtain ⟨m,md,tt⟩:=u.travel44 N x ch U sub A E' divs
   let ι:=algebraMap K L
   let a:=mapRingHom ι
   have span:Span Q (1048575+Roof47.excess v u.z) (4*1048575+cost D)
          (p.r u.z).natDegree v.t.natDegree δ:=
     ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
   have fee:=reserve44' N' span view F R (p.r u.z) m
   have pole:=Q.reservePoleOfNe (a v.t) (Polynomial.map_ne_zero v.tn) 65
   obtain ⟨W,wd,valid⟩:=fee.add pole
   have zd:(a v.t).natDegree=v.t.natDegree:=natDegree_map _
   let V:Submodule K (Q.space K):=Q.projSub W
   have le:finrank L W≤ finrank K V:=Q.projSub_bound W
   rw [Layout.dim,zd] at wd
   dsimp only at rk
   have rank:(Q.l+1)*k+(Q.i+1)*j< finrank K V:=by omega
   have extra:Q.l+4*Q.ceiling<(U.image u.tag47).card:=by omega
   rw [show 1300=10*Q.ceiling+60 by omega]
   refine u.tagLayoutSharp51 N x Q m V U sub many extra kp jp ?_ rank ce (by omega)
   intro _ _ y hy
   have mt:Nonempty (Travel51 d D.f1 D.f0 (p.r u.z) m (E' y) (u.tag47 y)
       Q.D Q.ws Q.R Q.W):=by
      rw [dd,rr,ww,ws]
      exact tt y hy
   obtain ⟨trav⟩:=mt
   have dy:equiv44 D.f1 D.f0 (u.tag47 y) dL:=by
     unfold equiv44
     rw [←liftRat_eval,←liftRat_eval,←(liftRat_d12 N N' _).1,←map_mul]
     exact congrArg (liftRat K L) (u.tagD51 N x (sub hy))
   have hd:=u.cancel_eq44 (sub hy) (divs y hy)
   have plan:=ok y hy
   rw [←dd] at plan
   exact payPole44 N N' span view F R kp jp v.t 65 v.tn (den y hy) trav (md.trans bw) u.hz.rn hd.2.1 rfl dy st
      p₀ p₁ p₂ plan W (fun a ha=>(valid a ha).1) (fun a ha=>(valid a ha).2)
#print axioms tagOffer44
end
section
include N N' in
theorem tagPlans44 (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
    (U:Finset K) (sub:U⊆u.V) (many:10648<(U.image u.tag47).card)
    (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y))
    (den:∀y∈U,v.t∣E' y)
    (δ:ℕ) (h' f':BiPoly L)
    (view:let D:=(x.d u.z u.hz.mem).D
          let a:=mapRingHom (algebraMap K L)
          View (1048575+Roof47.excess v u.z) (4*1048575+cost D+δ)
             (D.f1.map a) (D.f0.map a) h' f')
    (bw:(p.r u.z).natDegree≤1048575+Roof47.excess v u.z)
    (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (E₀ S₀ T Debt gapB:ℕ)
    (funds:PoleFunds44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (Roof47.excess v u.z))
    (e:E₀+3*1478821=4*1048575+cost (x.d u.z u.hz.mem).D)
    (s:S₀+Debt=44*1478821+8*E₀+17*gapB) (sd:Debt≤40000)
    (tr:5*1478821+2*E₀+Debt≤ T+120000) (tmax:T≤12000000)
    (tax:2*(145*(P₀.cost+R₀.cost)+263*(P₁.cost+R₁.cost)+408*408*Debt)+
      408*poleDebit44 (p.r u.z).natDegree v.t.natDegree (Roof47.excess v u.z)≤
      408*(2*foldBill44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree+poleGain44 (cost (x.d u.z u.hz.mem).D) v.t.natDegree+13872*gapB))
    (pay₀:let D:=(x.d u.z u.hz.mem).D
          ∀y∈U,earns44 P₀ R₀ D.f1 D.f0 h' f' (p.r u.z*v.t) (E' y) dL (u.tag47 y)
              (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree δ S₀ T)
    (pay₁:let D:=(x.d u.z u.hz.mem).D
          ∀y∈U,earns44 P₁ R₁ D.f1 D.f0 h' f' (p.r u.z*v.t) (E' y) dL (u.tag47 y)
              (1048575+Roof47.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree δ (S₀+T-(5*1478821+2*E₀)) T):
    let D:=(x.d u.z u.hz.mem).D
    ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤2*V.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤55∧A.natDegree≤124:=by
   rcases Funds44.poleOffers funds.toLayoutRange44 e s sd tr tax with a|b
   · exact u.tagOffer44 N N' x ch U sub many A E' divs den δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
   · exact u.tagOffer44 N N' x ch U sub many A E' divs den δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
#print axioms tagPlans44
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
