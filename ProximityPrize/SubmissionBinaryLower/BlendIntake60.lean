import ProximityPrize.SubmissionBinaryLower.BlendBill60
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open B6430Wall1R
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)
def Weighted64 (D:KerD45Data) (P Q T:K[X]) (ℓ:ℕ) (tax:ℤ):Prop:=
 ∃F⊆fitsProjective47 D P Q T \ (Finset.univ.filter fun i=>D.k i=0),
  4*1477700+2*((F.filter fun i=>D.k i=1).card:ℤ) ≤ 4*(F.card:ℤ)+4*((ℓ:ℤ)+Tloss47 D T)+tax
theorem weighted_plain64 {P Q T:K[X]}
 (many:1477700≤(fitsProjective47 D P Q T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
 Weighted64 D P Q T ℓ (2*(D.n1:ℤ)):=by
 let F:=fitsProjective47 D P Q T \ (Finset.univ.filter fun i=>D.k i=0)
 refine ⟨F,Finset.Subset.refl _,?_⟩
 change 1477700≤F.card+ℓ+Tloss47 D T at many
 have h:(F.filter fun i=>D.k i=1).card≤D.n1:=
  by unfold KerD45Data.n1;exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 omega
include a in
theorem intake_lower60 {j:K} (hj:j∈U) (δ:ℕ) {tax:ℤ}
 (many:Weighted64 D (P j) (S j*t) t ℓ tax):
 2*(4*1048575+(cost D:ℤ))+4*1477700+8*(S j*t).natDegree ≤
    (intake60 D (4*1048575+cost D+δ) (Graph47.strip44 D r t) (P j) (S j*t):ℤ)+
    2*(4*(r.natDegree:ℤ)+u.natDegree+5*t.natDegree)+4*((ℓ:ℤ)+Tloss47 D t)+tax:=by
 let W:=Graph47.strip44 D r t
 obtain ⟨F,sub,bill⟩:=many
 let B (v:L):=if (μ (P j)).eval v=centre60 D v*(μ (S j*t)).eval v then feeAt60 D v else 0
 have inc:F.image x⊆W:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact (a.strip_hit44 hj (Finset.mem_sdiff.mp (sub hi)).1).1
 have p (i:I) (hi:i∈F):4≤B (x i)+2*one D i:=by
  obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp (sub hi)
  have hn:D.k i≠0:=fun e=>h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have he:=(Finset.mem_filter.mp h1).2.2
  have hit:(μ (P j)).eval (x i)=centre60 D (x i)*(μ (S j*t)).eval (x i):=by
   rw[centre60,x_inj.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=unitFee60 D i by unfold B;rw[if_pos hit,feeAt60,x_inj.extend_apply]]
  unfold unitFee60 one flag
  split_ifs<;>omega
 have s₁:(∑i∈F,B (x i))≤∑v∈W,B v:=by
  rw[←Finset.sum_image x_inj.injOn]
  exact Finset.sum_le_sum_of_subset inc
 have s₂:(∑i∈F,one D i)=(F.filter fun i=>D.k i=1).card:=by
  have q: (∑i∈(F.filter fun i=>D.k i=1),(1:ℕ))=∑i∈F,if D.k i=1 then 1 else 0:=Finset.sum_filter ..
  rw[Finset.sum_const,smul_eq_mul,mul_one] at q
  refine Eq.trans ?_ q.symm
  apply Finset.sum_congr rfl
  intro i _
  unfold one flag
  split_ifs<;>rfl
 have p₁:=Finset.sum_le_sum p
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at p₁
 have fee:4*1477700≤((∑v∈W,B v : ℕ):ℤ)+4*((ℓ:ℤ)+Tloss47 D t)+tax:=by omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (liftH D (P j) (S j*t)).natDegree:=a.strip_debit44 hj
 unfold intake60 skyMass60 bill60
 rw[image60 D (P j) (S j*t) (a.qn hj),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,←Finset.mul_sum]
 unfold W B at fee
 rw[coe_mapRingHom] at fee
 unfold W at db
 omega
