import ProximityPrize.SubmissionBinaryLower.BlendTrim60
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
set_option maxHeartbeats 2000000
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
include N NL in
theorem recover60 {ℓ:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:60000000000≤ U.card)
  (inj:Set.InjOn u.tag47 ↑U)
  (M:K[X])
  (ct:ChartNative47 (x.d u.z u.hz.mem).D)
  (tp:B6430Wall1R.TInput47 (x.d u.z u.hz.mem).D v.t)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  (res50:∀n:Projective47.Normal (x.d u.z u.hz.mem).D v.t,
    Power52 (x.d u.z u.hz.mem).D v.t n.G)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (1521+ℓ+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (pair:∀i∈U,∀l∈U,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i))
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (cut:ℕ) (red:∀y∈U,cut≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (price:let D:=(x.d u.z u.hz.mem).D;Criteria60 (cost D) (312821+2*D.n3) (cost D) D.n0 D.n1 D.n3 (p.r u.z).natDegree M.natDegree v.t.natDegree (Roof47.excess v u.z)
   (Tloss47 D v.t) ℓ (EuclideanDomain.gcd v.t (D.gj 0)).natDegree cut)
  (costs:let D:=(x.d u.z u.hz.mem).D;(∑v∈Graph47.strip44 D (p.r u.z) v.t,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*(p.r u.z).natDegree+3*M.natDegree+18*v.t.natDegree+18*(Roof47.excess v u.z)+5*Tloss47 D v.t+
    5*(EuclideanDomain.gcd v.t (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)))
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,4*1477540+cost D≤(∑i∈fitsProjective47 D (u.numer y) (p.r y*v.t) v.t,unitFee60 D i)+
        4*(ℓ+Tloss47 D v.t)+(312821+2*D.n3))
  (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) cut ℓ):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree=0∧A.natDegree≤15∧(g.coeff 0).natDegree≤1000000:=by
  intro D
  obtain ⟨W,sw,m,A,E',G,a,divs⟩:=normalize44 ct tp res50 pr pair
  have n:59000000000≤ W.card:=by have:=ok.funds.zlo;omega
  have di (y:K) (hy:y∈W):u.cancel44 y (A y) (E' y*v.t):=by
   obtain ⟨c,cn,cp,ea,eb⟩:=divs y hy
   refine ⟨c,cn,cp,ea,?_⟩
   change p.r y*v.t=_
   rw[eb,mul_assoc]
  have safe (y:K) (hy:y∈W):IsCoprime (E' y) D.ResY:=by
   obtain ⟨c,_,_,_,eb⟩:=divs y hy
   exact (clean y (sw hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
  have cap (y:K) (hy:y∈W):(E' y).natDegree+cut≤(p.r u.z).natDegree:=by
   obtain ⟨c,cn,_,ea,eb⟩:=divs y hy
   let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
   have ha:h∣c*A y:=by rw[←ea];exact EuclideanDomain.gcd_dvd_right _ _
   have hb:h∣c*E' y:=by rw[←eb];exact EuclideanDomain.gcd_dvd_left _ _
   have hc:h∣c:=by
     obtain ⟨m,n,eq⟩:=a.cop y hy
     have w:=dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)
     rwa [show m*(c*A y)+n*(c*E' y)=c*(m*A y+n*E' y) by ring,eq,mul_one] at w
   have lm:=(red y (sw hy)).trans (natDegree_le_of_dvd hc cn)
   have dd:=(pr.base y (sw hy)).2.1
   rw[eb,natDegree_mul cn (a.base y hy).1] at dd
   omega
  obtain ⟨V,sv,mv,B₀,a₀,recov,ad,bd⟩:=u.recoverGraph44 N NL x ch W (sw.trans sub) n (inj.mono (show (↑W:Set K)⊆↑U from sw))
    A E' di M G ct s k a safe cut cap ok
  change Recovered d D.f1 D.f0 B₀ a₀ 1300 V at recov
  obtain ⟨T,ts,nt,tracked⟩:=recov.clean
  have iw:=inj.mono (show (↑W:Set K)⊆↑U from sw)
  obtain ⟨Y₁,ys₁,cy,ys'⟩:=labels iw (ts.trans sv)
  obtain ⟨Y₀,yy,ny,pure⟩:=thin60 Y₁ u.numer p.r v.t a.tn (fun i hi j hj=>
   pair i (sw (ys₁ hi)) j (sw (ys₁ hj)))
  have ys:=yy.trans ys₁
  have large:72000000≤Y₀.card:=by have:=ok.funds.zlo;omega
  let R:=fun i:↥Y₀=>μ (A i)
  let S':=fun i:↥Y₀=>μ (E' i*v.t)
  let y:=fun i:↥Y₀=>ψ (R i)/ψ (S' i)
  have valid (i:↥Y₀):=u.cancel_eq44 (sub (sw (ys i.property))) (di i (ys i.property))
  have up (i:↥Y₀):
    y i=liftRat K L (u.tag47 i) ∧
    V(y i) (a₀.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (B₀.map μ)=(V(y i) (a₀.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote N NL (valid i).2.1 (valid i).1 (u.tagD51 N x (sub (sw (ys i.property))))
    (tracked _ (ys' i (yy i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:a₀.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
    (show 1048575≤1048575+Roof47.excess v u.z from Nat.le_add_right _ _)
    (show cost D+2≤346002 from Nat.add_le_add_right ok.funds.thi 2)
  have sh:Sheet (1048575+Roof47.excess v u.z) c.G c.J c.d c.e (a₀.map μ) (B₀.map μ) R S':=by
   refine c.assemble recov.jet.gn recov.rel
    (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (valid i).2.1)
    ?_ ?_ (fun i=>(up i).2.1) ?_
   ·intro i
    obtain ⟨l,_,_,ea,_⟩:=di i (ys i.property)
    have cop:IsCoprime (A i) v.t:=(pure i i.property).symm.of_isCoprime_of_dvd_left
      ⟨l,ea.trans (mul_comm _ _)⟩
    exact ((a.cop i (ys i.property)).mul_right cop).map μ
   ·intro i
    change ((A i).map ι).natDegree≤_+((E' i*v.t).map ι).natDegree
    rw[natDegree_map,natDegree_map]
    exact (valid i).2.2
   intro i j e
   change y i=y j at e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (iw (ys i.property) (ys j.property) ((liftRat K L).injective e))
  have better (i:K) (hi:i∈Y₀):4*1477540+cost D≤
     (∑j∈fitsProjective47 D (A i) (E' i*v.t) v.t,unitFee60 D j)+4*(ℓ+Tloss47 D v.t)+(312821+2*D.n3):=by
   obtain ⟨l,_,_,ea,eb⟩:=di i (ys hi)
   exact strong60 (ℓ:=ℓ) D ea (show p.r i*v.t=l*(E' i*v.t) from eb)
    (pr.base i (sw (ys hi))).2.2.1 (strong _ (sw (ys hi)))
  obtain ⟨h,sz⟩:=globalBound60 NL a ct s k safe cap ys large better costs price ok.funds c sh
   (fun i=>(up i).2.2)
  have ad':=c.gd
  have bd':=c.bd.trans c.high
  rw[natDegree_map_eq_of_injective mi,h] at ad' bd'
  refine ⟨V,sv.trans (Finset.image_mono _ sw),mv,B₀,a₀,recov,Nat.eq_zero_of_le_zero ad',bd',?_⟩
  by_cases na:a₀.coeff 0=0
  ·rw[na,natDegree_zero];exact Nat.zero_le _
  have nz:(a₀.map μ).coeff 0≠0:=by
   rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr na
  have z:=c.gc 0 nz
  rw[coeff_map,zero_mul,add_zero,coe_mapRingHom,natDegree_map] at z
  exact z.trans sz
