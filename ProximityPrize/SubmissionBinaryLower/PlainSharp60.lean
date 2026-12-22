import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPlans51
set_option Elab.async false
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
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47
open LinearJet.Pencil.Reduced.Equiv
local notation "ι" => algebraMap K L
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
include N in
theorem sharp60 (D:KerD45Data) (tag:K→ RatK)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {l i k k₂:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:10648<(U.image tag).card)
  (F:Five60 K M) (inj:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (tc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (ac:∀a,(F.a a).natDegree≤ i)
  (bc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).b.natDegree≤ l)
  (kp:0< k) (jp:0< k₂)
  (ok:
    ∀y∈U,let r:=tag y
       let z:=value51 D.f1 D.f0 d r
       (∀a,F.out r z a=0)∧paid k (F.one r z)∧paid k₂ (F.two r z))
  (rows:
    ∃t⊆U.image tag,t.card≤190∧∀a,
     (∀y∈t,F.one y (value51 D.f1 D.f0 d y) a=0)→
     ∀y∈U.image tag,F.one y (value51 D.f1 D.f0 d y) a=0)
  (pc:∀a,(F.top a).natDegree≤66)
  (topRows:∀w:Finset RatK,∃t⊆w,t.card≤65∧∀a,(∀y∈t,E(y) (F.top a)=0)→
   ∀y∈w,E(y) (F.top a)=0)
  (room:190*k+65*k₂< finrank K M)
  (ic:i≤82) (lc:l≤96)
  (cc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).c.natDegree≤110):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤2*T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤55∧A.natDegree≤124:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.f1_natDegree_eq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image tag,F.out y (value51 D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image tag):=by
  refine extractFive60 N (nativePlane51 D) hn (fun a=>(derivative_eq_zero_iff_sq a).mp)
   (D.f1_natDegree_eq.trans_le (by decide:4≤5)) D.f0_natDegree_le many ?_ ?_
   F inj flat qq tc pc kp jp ?_ ?_ rows topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).1
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).2
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2.1
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2.2
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image tag):=F.ok v (qq v)
 have qa:Q.a.natDegree≤111:=(ac v).trans (by omega)
 have qb:Q.b.natDegree≤111:=(bc v).trans (by omega)
 have qc:Q.c.natDegree≤111:=(cc v).trans (by omega)
 have qt:Q.top.natDegree≤111:=(pc v).trans (by decide)
 exact ⟨_,Finset.Subset.refl _,by omega,A,a,recov,recov.bounds60 many Q q (tc v) qa qb qc qt
    (fun za zb zc ze zt=>vn (F.shiftInj _ inj v za zb zc ze zt))⟩
include N in
theorem layout60 (D:KerD45Data) (tag:K→ RatK)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k k₂:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:10648<(U.image tag).card)
  (kp:0< k) (jp:0< k₂)
  (ok:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=tag y
       let z:=value51 D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)∧paid k (fun a:V=>F.one r z a.val) ∧
       paid k₂ (fun a:V=>F.two r z a.val))
  (room:190*k+65*k₂< finrank K V) (nc:b.ceiling≤124) (ic:b.i≤82) (lc:b.l≤96) (yc:b.col 1≤110) (pc:b.col 4≤66):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤2*T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤55∧A.natDegree≤124:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.f1_natDegree_eq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (1:K[X]) μ
 let Fv:Five60 K V:=
  ⟨F.a.comp V.subtype,F.b.comp V.subtype,F.c.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have il:b.i≤ b.l:=by unfold Layout.l;omega
 have n:=nativePlane51 D
 have hd:=D.f1_natDegree_eq.le
 have fd:=D.f0_natDegree_le
 refine sharp60 N D tag U dy many Fv ?_ ?_ ?_ ?_ ?_ kp jp ok ?_ ?_ ?_ room ic lc ?_
 ·intro a ha hb hc he ht
  exact Subtype.ext (b.faithful (1:K[X]) μ n hn (one_ne_zero: (1:K[X])≠0) a.val ha hb hc he ht)
 ·exact fun a=> b.flat (1:K[X]) μ n a.val
 ·intro a
  have m:=b.tc (1:K[X]) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.1.trans nc,m.2.2.2.1.trans nc,m.2.2.2.2.trans nc⟩
 ·exact fun a=> b.ac (1:K[X]) μ a.val hd fd
 ·exact fun a=> b.bc (1:K[X]) μ a.val hd fd
 ·obtain ⟨T,sub,size,rows⟩:=b.chooseRows52 D.f1 D.f0 (1:K[X]) μ (U.image tag)
   (value51 D.f1 D.f0 d) ic yc
  exact ⟨T,sub,size,fun a=>rows a.val⟩
 ·exact fun a=>(b.colDeg (1:K[X]) μ a.val hd fd 4).trans pc
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.chooseTop60 D.f1 D.f0 (1:K[X]) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
 ·exact fun a=> b.cc (1:K[X]) μ a.val hd fd ic yc
