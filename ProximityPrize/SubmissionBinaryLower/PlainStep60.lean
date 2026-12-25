import ProximityPrize.SubmissionBinaryLower.PlainRecover60
import ProximityPrize.SubmissionBinaryLower.GapSignal63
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
theorem strongOne60 {C₀:Finset I} (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card)
 (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C₀).card+(ℓ+1441)):
 ∀y∈U,1477620≤(fitsProjective47 D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D 1:=by
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have ce:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 intro y hy
 let F:=fitsProjective47 D (P y) 1 1
 have ss:(F\C₀)⊆((F\Z₀)∪(Z₀\C₀)):=by
  intro i hi
  obtain ⟨hf,hc⟩:=Finset.mem_sdiff.mp hi
  by_cases e:i∈Z₀
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨e,hc⟩)
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf,e⟩)
 have n:=(Finset.card_le_card ss).trans (Finset.card_union_le _ _)
 rw[Finset.card_sdiff_of_subset ce] at n
 have h:1479061≤(F\C₀).card+(ℓ+1441):=fits _ hy
 have m:=Finset.card_le_card ce
 rw[one_mul]
 have eq:D.n0=Z₀.card:=by unfold n0; rfl
 have a:1477620≤(F\Z₀).card+Z₀.card+Tloss47 D 1:=by omega
 rw[←eq] at a
 exact a
theorem unitGcd60 (D:KerD45Data):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
