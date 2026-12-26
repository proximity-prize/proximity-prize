import ProximityPrize.SubmissionBinaryLower.FlexSignal60

set_option linter.all false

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
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
section
include N NL in
theorem vertSheet60 {ℓ:ℕ} (x:Pin f w g P Az)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (1681+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (tp:B6430Wall1R.TInput47 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
  (tz:v.t.natDegree≤5000)
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1477380≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000) (tu:cost (x.d u.z u.hz.mem).D≤353200)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D):
  let D:=(x.d u.z u.hz.mem).D
  let W:=1048575+Roof47.excess v u.z
  ∃Y₀:Finset K,70000000≤ Y₀.card ∧
  ∃R S:(↥Y₀)→ L[X],∃c:Vert W (cost D) (a.map μ) (A.map μ),
   Sheet W c.G c.J 0 c.e (a.map μ) (A.map μ) R S ∧
   (∀i,(S i).natDegree≤(p.r u.z).natDegree-limit+v.t.natDegree) ∧
   (∀i,let y:=ψ (R i)/ψ (S i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y) ∧
   (∀i,hasHits D v.t (R i) (S i) ℓ) ∧
   (∀i,SplitT (D.f1.map μ) (a.map μ) (μ v.t) (S i)) ∧
   (∀i,Push.form (D.f1.map μ) 4 (R i) (S i)≠0)∧Joined60 D v.t (p.r u.z) M ℓ R S:=by
  intro D W
  change Recovered d D.f1 D.f0 A a 1300 V at recov
  obtain ⟨T,ts,n,tracked⟩:=recov.clean
  obtain ⟨Y₁,ys₁,cy,ys'₁⟩:=labels inj (ts.trans sv)
  have n₀:a.coeff 0≠0:=by
   simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.jet.gn)
  obtain ⟨N₀⟩:=Projective47.normal47 ct tp
  obtain ⟨Y₂,s₂,n₂,pm⟩:=N₀.trim Y₁ u.numer p.r
    (fun i hi=>(pr.base _ (ys₁ hi)).2.2.2.2.1)
    (fun i hi j hj=>pair i (ys₁ hi) j (ys₁ hj))
  obtain ⟨Y₃,s₃,n₃,pc⟩:=N₀.trimNum64 Y₂ u.numer p.r
    (fun i hi j hj=>pair i (ys₁ (s₂ hi)) j (ys₁ (s₂ hj)))
  obtain ⟨Y₀,s₀,ns,clean⟩:=p.clean hq Y₃ (D.gj 2*a.coeff 0) (mul_ne_zero D.g2_ne_zero n₀)
  have csub:Y₀⊆Y₁:=s₀.trans (s₃.trans s₂)
  have ys:=csub.trans ys₁
  have mys:Y₀.card≥70000000:=by
   have b:=(degABC D).1
   have t:=natDegree_mul_le (p:=D.gj 2) (q:=a.coeff 0)
   change cost D≤353200 at tu
   omega
  choose R S cop sn eq cap max hit more using fun i:↥Y₀=>u.one44 pr strong sub (ys i.property) limit (cut i (ys i.property))
  let r:=fun i:↥Y₀=>μ (R i)
  let s:=fun i:↥Y₀=>μ (S i)
  let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
  have up (i:↥Y₀):
    y i=liftRat K L (u.tag47 i) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote N NL (sn i) (eq i) (u.tagD51 N x (sub (ys i.property)))
    (tracked _ (ys'₁ i (csub i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c⟩:=vert_of gn ((natDegree_map_eq_of_injective mi a).trans ad) (natDegree_map_le.trans bd)
    (show 1048575≤ W from Nat.le_add_right _ _) (tu.trans (by decide))
  have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
  have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (r i) (s i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz ((_root_.map_ne_zero_iff μ mi).mpr (sn i)) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←liftRat_eval]
   exact (_root_.map_ne_zero _).mpr (u.tagH51 x (sub (ys i.property)))
  choose C₀ cr pa qb using fun i=>more i
  have rc (i:↥Y₀):IsCoprime (p.r u.z) (S i):=by
   have di:=pr.base i (ys i.property)
   exact (di.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right
     (by rw[qb i];exact dvd_mul_left _ _)
  have det (i j:↥Y₀):p.r u.z∣R i*S j-S i*R j:=by
   by_cases e:i=j
   ·rw[e,mul_comm,sub_self];exact dvd_zero _
   have dv:=(pr.pair _ (ys i.property) _ (ys j.property)
     (fun h=>e (Subtype.ext h))).2
   apply ((cr i).mul_right (cr j)).dvd_of_dvd_mul_left
   have t:=dvd_mul_of_dvd_left dv v.t
   rw[show (u.numer i*p.r j+u.numer j*p.r i)*v.t=
     u.numer i*(p.r j*v.t)+u.numer j*(p.r i*v.t) by ring,pa i,pa j,qb i,qb j] at t
   rw[sub_eq_add_neg,CharTwo.neg_eq]
   convert t using 1
   ring
  have ct₀ (i:↥Y₀):IsCoprime v.t (C₀ i):=
   (pc i (s₀ i.property)).of_isCoprime_of_dvd_right ⟨_,pa i⟩
  have dt₀ (i:↥Y₀):μ v.t∣s i:=by
   apply _root_.map_dvd μ
   exact (ct₀ i).dvd_of_dvd_mul_left (by rw[←qb i];exact dvd_mul_left _ _)
  have payT (i:↥Y₀):∃C₁ B₁:L[X],IsCoprime (μ v.t) C₁∧IsCoprime (μ v.t) B₁∧
    C₁^4*Push.form (D.f1.map μ) 4 (r i) (s i)=(μ v.t)^4*μ N₀.G*B₁:=by
   have h:Push.form D.f1 4 (R i) (S i)=liftH D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[frmRat _ _ D.f1_natDegree_eq.le (sn i) (eq i).symm,(hom51 D _ _ _ (eq i)).1]
   have hh:liftH D (u.numer i) (p.r i*v.t)=C₀ i^4*liftH D (R i) (S i):=by
    rw[pa i,qb i];unfold liftH;ring
   refine ⟨μ (C₀ i),μ (N₀.form (u.numer i) (p.r i)),(ct₀ i).map μ,
     (pm i (s₃ (s₀ i.property))).map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans (N₀.hform _ _))
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
   exact k
  have joined:Joined60 D v.t (p.r u.z) M ℓ r s:=by
   refine ⟨?_,fun i=>(rc i).map μ,?_,?_,pr.rc,
     fun i j=>dvd_sub (dvd_mul_of_dvd_right (dt₀ j) _) (dvd_mul_of_dvd_left (dt₀ i) _),
     ur68,μ N₀.G,map_dvd μ N₀.gt,
     map_dvd μ (EuclideanDomain.dvd_gcd N₀.gt ⟨_,N₀.c⟩),payT⟩
   ·intro i
    have di:=pr.base i (ys i.property)
    have sig:=signalOne60 (pa i) (qb i) di.2.2.1 (strong i (ys i.property))
    simp only[wage,target_eq,marksLow_eq]
    exact sig
   ·intro i j
    have a:=map_dvd μ (det i j)
    rw[map_sub,map_mul,map_mul] at a
    exact a
   intro i
   have h:Push.form D.f1 4 (R i) (S i)=liftH D (R i) (S i):=by
    apply IsFractionRing.injective K[X] RatK
    rw[frmRat _ _ D.f1_natDegree_eq.le (sn i) (eq i).symm,(hom51 D _ _ _ (eq i)).1]
   obtain ⟨M',fac,mr⟩:=(pr.graph i (ys i.property)).2.2
   have hh:liftH D (u.numer i) (p.r i*v.t)=C₀ i^4*liftH D (R i) (S i):=by
    rw[pa i,qb i];unfold liftH;ring
   refine ⟨μ (C₀ i),μ M',(cr i).map μ,mr.symm.map μ,?_⟩
   have k:=congrArg μ (hh.symm.trans fac)
   rw[←h,map_mul,map_mul,map_mul,map_pow,map_pow,Push.form_map] at k
   exact k
  have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ v.t) (s i):=by
   have x:=pr.base i (ys i.property)
   have div:S i∣p.r i*v.t:=⟨C₀ i,(qb i).trans (mul_comm _ _)⟩
   refine ⟨μ (p.r i),by rw[←map_mul];exact map_dvd μ div,
    (Polynomial.map_ne_zero_iff (ι).injective).mpr x.1,x.2.2.2.2.1.map μ,?_⟩
   rw[coeff_map,coeff_map,←map_mul]
   rw[show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
   exact (clean i i.property).map μ
  refine ⟨Y₀,mys,r,s,c,?_,fun i=>(eqs i).trans_le (by have h:=max i;omega),fun i=>(up i).2.2,hit,splitT,fn,joined⟩
  refine c.assemble recov.jet.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
   (fun i=>(cop i).map μ) ?_ (fun i=>(up i).2.1) ?_
  ·intro i
   rw[eqs]
   exact (natDegree_map_le (f:=ι)).trans (cap i)
  intro i j e
  change y i=y j at e
  rw[(up i).1,(up j).1] at e
  exact Subtype.ext (inj (ys i.property) (ys j.property) ((liftRat K L).injective e))
end
include N NL in
theorem survey60 {ℓ:ℕ} (x:Pin f w g P Az) (le:ℓ≤(x.d u.z u.hz.mem).D.n0)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X]) (ur68:M∣p.r u.z)
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (1681+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (tp:B6430Wall1R.TInput47 (x.d u.z u.hz.mem).D v.t)
  (pair:∀i∈U,∀j∈U,i≠j→IsCoprime v.t (u.numer i*p.r j+u.numer j*p.r i))
  (tz:v.t.natDegree≤5000)
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1477380≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:73000000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000) (tu:cost (x.d u.z u.hz.mem).D≤353200)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  {s:KerD45Syzygy (x.d u.z u.hz.mem).D} (t:Twin s):
  ∃t₀:Survey (x.d u.z u.hz.mem).D v.t (Roof47.excess v u.z) ((p.r u.z).natDegree-limit)
   dL (a.map μ) (A.map μ),Joined60 (x.d u.z u.hz.mem).D v.t (p.r u.z) M ℓ t₀.P t₀.Q:=by
  obtain ⟨Y₀,n,R,S,c,sh,qd,eq,hits,clean,fn,joined⟩:=
    u.vertSheet60 N NL x U sub inj M ur68 limit cut pr tp pair tz strong V sv many A a recov hq ad bd sz tu ct
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have e:A.natDegree≤ c.e:=by
   rw[←natDegree_map_eq_of_injective mi]
   exact c.bd
  have rn:=hres44 t ct recov e
  have hc:=(capNative51 ct (Roof47.excess v u.z)).2.2.1
  exact ⟨⟨Y₀,n,R,S,c,⟨sh,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,qd,eq,
    fun i=>le_trans (hits i) (Nat.add_le_add_right (Nat.add_le_add_left le _) _),clean,v.tn,ct,cap⟩,joined⟩
