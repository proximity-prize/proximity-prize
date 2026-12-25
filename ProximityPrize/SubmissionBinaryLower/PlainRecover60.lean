import ProximityPrize.SubmissionBinaryLower.PlainOffer60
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
open Sphere47 Sphere47.Crop51
open Push Field44 LinearJet.Pencil.Reduced.Equiv
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Plain60
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:KerD45Syzygy D}
local notation "τ" => (fun y:K=>φ (P y))
theorem tagInj60 (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem oneGraph60 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1521)):
 Graph47 D U P (fun _=>1) 1 1 1 1 0 (loss44 D ℓ 1):=by
 rw[loss44,unitLoss60,add_zero,add_comm 1521]
 exact Graph47.scalar inj deg graph fits
include N NL in
theorem recover60
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1521))
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=slope60 N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=oneGraph60 inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=window44 a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((tagInj60 inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok hw
 have tax:=tax44 a ok tr hw band de c₀ c₁
 have time:7348060+2*chosenE D+(debt44 D ℓ 1 1 1+width)≤Z₀+191000:=by
  have tm:=ok.time
  clear * - tm tr e₀ hw band
  unfold debt44
  unfold drag52 at tr band
  omega
 have d₀:=fun (y:K) (hy:y∈W)=>credit44 a ok f top de (sw hy) (by omega) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=plans60 N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (chosenE D) (amount44 D ℓ 1 1 1 0 width) Z₀ (debt44 D ℓ 1 1 1+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax tax
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
