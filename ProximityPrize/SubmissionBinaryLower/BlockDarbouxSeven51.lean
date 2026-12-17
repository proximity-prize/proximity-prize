import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertFiber51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxResidual51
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
set_option maxHeartbeats 1200000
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

namespace Field44
variable {ι':Type} [Fintype ι'] {T:K[X]} {R S':ι'→ L[X]}
def farQuota51 (D:KerD45Data) (T:K[X]) (m e:ℕ):ℝ:=
  if m=1∧e=16 then quota D T+3*D.n1 else quota D T

def farOutlay51 (D:KerD45Data) (m e:ℕ):ℝ:=
  if m=1∧e=16 then outlay D+57*D.n1 else outlay D

private def rate7 (k:ℕ):ℕ:=if rateOf k=4 then 7 else rateOf k

theorem quota7_gen {J':Type} [Fintype J'] [DecidableEq J'] (k:J'→ℕ) (u:J'→ Prop) [DecidablePred u]
   (v:J'→ℕ) (eq:∀i,v i=if u i then rate7 (k i) else 0)
   (z:ℕ)
   (h:1478821≤(Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0)).card+
      (Finset.univ.filter (fun i=>k i=0)).card+z):
   let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
   let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
   10*(1478821-a-z-b)+4*b+3*b≤∑i,(v i:ℝ):=by
   intro a b
   rw [show (Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0))=
          Finset.univ.filter (fun j=>u j ∧ k j≠0) by ext j;simp] at h
   have q (j:J'):
      (if u j ∧ k j≠0 then (10:ℝ) else 0)≤(v j:ℝ)+(if k j=1 then (3:ℝ) else 0):=by
      rw [eq,rate7,rateOf]
      by_cases hk:k j=0
      · simp [hk]
      by_cases hu:u j <;> by_cases hl:k j=1 <;> norm_num [hk,hu,hl]
   have d:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>q j
   rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at d
   simp only [Finset.sum_const,nsmul_eq_mul] at d
   have l:(1478821:ℝ)≤((Finset.univ.filter (fun j=>u j ∧ k j≠0)).card:ℝ)+a+z:=by
      unfold a;exact_mod_cast h
   change _≤(∑i,(v i:ℝ))+b*3 at d
   linarith only [d,l]
theorem one_quota7 (i:ι') (h:hasHits D T (R i) (S' i)):
    quota D T+3*D.n1≤∑j:I,(wage R S' (target D) (lift7 (cell D)) (some (point j)) i:ℝ):=by
   unfold quota n0 n1
   unfold hasHits countSet n0 at h
   refine quota7_gen D.k (fun j=>(R i).eval (point j)=ι (D.y j)*(S' i).eval (point j))
     (fun j=>wage R S' (target D) (lift7 (cell D)) (some (point j)) i) ?_ (Tloss47 D T) h
   intro j
   rw [wage,target_eq,lift7,cell_eq]
   rfl

theorem sum_fee7 {W:Finset L} (inc:spots⊆W) (D:KerD45Data):
    ∑x∈places W,tariff7 (cell D) x=outlay D+57*D.n1:=by
   rw [on_grid inc _ rfl (fun x n=>by norm_num [tariff7,off_cell D n])]
   have e (i:I):tariff7 (cell D) (some (point i))=
       (rate D i:ℝ)^2+(if D.k i=1 then (57:ℝ) else 0):=by
     rw [tariff7,cell_eq,rate]
     by_cases h:D.k i=0
     · norm_num [h]
     by_cases b:D.k i=1<;>norm_num [h,b]
   simp_rw [e]
   rw [Finset.sum_add_distrib,squares,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   unfold n1
   ring

theorem sum_quota7 {W:Finset L} (inc:spots⊆W)
    (hits:∀i,hasHits D T (R i) (S' i)):
    (Fintype.card ι':ℝ)*(quota D T+3*D.n1)≤ massK W (wage R S' (target D) (lift7 (cell D))):=by
   rw [massK,Finset.sum_comm]
   have b (i:ι'):(quota D T+3*D.n1)≤∑x∈places W,(wage R S' (target D) (lift7 (cell D)) x i:ℝ):=by
     rw [on_grid inc _ (by rw [wage,Nat.cast_zero]) (fun x n=>by simp [wage,lift7,off_cell D n])]
     exact one_quota7 i (hits i)
   have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
   exact m
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
