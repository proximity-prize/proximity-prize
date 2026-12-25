import ProximityPrize.SubmissionBinaryLower.PlainField60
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
theorem blocked60 {loss:ℕ} (sloss:loss≤gapLoss63 D) (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(fitsProjective47 D (P y) 1 1).card+(ℓ+1521))
 (mass:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (strong:∀y∈U,1477540≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+Tloss47 D 1)
 (many:59000000000≤U.card)
 (input:AbInput47 s) (le:ℓ≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (bad:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤342728128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=price60 ct input le half quarter sloss δ pos gl bad
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.native_exists K
 obtain ⟨dL,NL⟩:=FifthJet.native_exists L
 obtain ⟨V,A,a,recov,k,sd⟩:=field60 N NL (sloss.trans (gapLoss63_le D)) ct cap inj deg graph fits mass strong many ok t fc pr
 obtain ⟨H,M⟩:=unitRoof60 D
 obtain ⟨tp,jet⟩:=unitInput60 D
 exact k.solve60 (limit:=0) NL sd (fun he=>Survey.leadingDiv60 k t recov he)
  t fc tp jet (nodes60 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.funds
  (by rw[unitLoss60];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,unitLoss60,unitGcd60];exact gate)
theorem priceAB60 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (input:AbInput47 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card) (subHalf:2*ℓ≤C₀.card) (sm:C₀.card≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C₀).card+(ℓ+1521))
 (signal:∀y∈U,FullSignal67 D (fitsProjective47 D (P y) 1 1))
 (many:59000000000≤U.card):
 342728128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-((D.n0:ℤ)-C₀.card)≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 -- Keep the count of omitted zero-order sites in the scalar payment.
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0; rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let loss:=min (gapLoss63 D) (ℓ+(D.n0-C₀.card))
 have sloss:loss≤gapLoss63 D:=min_le_left _ _
 have gl:2*(loss:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:loss≤ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear * - k subHalf sm
  omega
 have improve (y:K) (hy:y∈U):
   1477540≤(fitsProjective47 D (P y) 1 1 \ Z₀).card+loss:=by
  let A:=fitsProjective47 D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1479061≤(A \ C₀).card+(ℓ+1521):=fits y hy
  have k:1477540≤(A \ Z₀).card+gapLoss63 D:=(signal y hy).1
  change 1477540≤(A \ Z₀).card+loss
  unfold loss
  clear * - bound h k
  omega
 exact lt_of_not_ge (blocked60 (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
   (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   signal (fun y hy=>by rw[one_mul];exact (improve y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half quarter)
