import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPlans51
set_option linter.all false
set_option Elab.async false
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
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (F:Five60 K M) (inj:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (tc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree≤69)
  (pc:∀a,(F.top a).natDegree≤14)
  (kp:0< k)
  (ok:
    ∀y∈U,let r:=tag y
       let z:=value51 D.f1 D.f0 d r
       (∀a,F.out r z a=0)∧paid k (F.four r))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card≤13∧∀a,(∀y∈t,E(y) (F.top a)=0)→
   ∀y∈w,E(y) (F.top a)=0)
  (room:13*k< finrank K M):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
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
   F inj flat qq tc pc kp ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).1
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).2
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image tag):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.bounds60 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
include N in
theorem layout60 (D:KerD45Data) (tag:K→ RatK)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (kp:0< k)
  (ok:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=tag y
       let z:=value51 D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)∧paid k (fun a:V=>F.four r a.val))
  (room:13*k< finrank K V) (nc:b.ceiling≤124) (mc:b.col 1≤69) (pc:b.col 2≤14):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.f1_natDegree_eq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (1:K[X]) μ
 let Fv:Five60 K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=nativePlane51 D
 have hd:=D.f1_natDegree_eq.le
 have fd:=D.f0_natDegree_le
 refine sharp60 N D tag U dy many Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (1:K[X]) μ n hn (one_ne_zero: (1:K[X])≠0) a.val hm he ht)
 ·exact fun a=> b.flat (1:K[X]) μ n a.val
 ·intro a
  have m:=b.tc (1:K[X]) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.colDeg (1:K[X]) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.colDeg (1:K[X]) μ a.val hd fd 2).trans pc
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.chooseTop60 D.f1 D.f0 (1:K[X]) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
