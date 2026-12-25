import ProximityPrize.SubmissionBinaryLower.BlendBill60
set_option linter.all false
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
/-- The agreement gap bounds the fee on the actual set of agreements. -/
theorem income65 (D:KerD45Data) (A:Finset I) (many:1477540≤ A.card)
 (cap:∀i,D.k i≤3) (gap:B6401FactorBound.G_val D.W_F D.k A<74501) :
 4*1477540+cost D≤(∑i∈A,unitFee60 D i)+312821+2*D.n3:=by
 have each (i:I) (hi:i∈A):
   1+(if D.k i=1 then 1 else 0)+3*(if D.k i=2 then 1 else 0)+
    5*(if 3≤D.k i then 1 else 0) ≤ unitFee60 D i+2*(if 3≤D.k i then 1 else 0)+(if D.k i=0 then 1 else 0):=by
  have:=cap i
  unfold unitFee60
  split_ifs<;>omega
 have h:=Finset.sum_le_sum each
 simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one] at h
 simp only [Finset.sum_boole, Nat.cast_id] at h
 have h3:(A.filter fun i=>3≤D.k i).card≤D.n3:=by
  unfold KerD45Data.n3
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
 unfold B6401FactorBound.G_val at gap
 have lo:=D.hWF_lo
 unfold B6407NativePlace.Fourth47.cost
 norm_num[wY] at lo gap ⊢
 omega

theorem plainIncome65 (D:KerD45Data) (F:Finset I) (T:K[X]) (ℓ:ℕ)
 (many:1477540≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
 4*1477540+0≤(∑i∈F,unitFee60 D i)+4*(ℓ+Tloss47 D T)+2*D.n1:=by
 let V:=F \ (Finset.univ.filter fun i=>D.k i=0)
 have pay (i:I) (hi:i∈V):4≤unitFee60 D i+2*one D i:=by
  have ne:D.k i≠0:=fun e=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  unfold unitFee60 one flag
  split_ifs<;>omega
 have hi:∑i∈V,one D i≤D.n1:=by
  rw[←sums1]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have lb:(∑i∈V,unitFee60 D i)≤∑i∈F,unitFee60 D i:=
   Finset.sum_le_sum_of_subset Finset.sdiff_subset
 have h:=Finset.sum_le_sum pay
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at h
 change 1477540≤V.card+ℓ+Tloss47 D T at many
 omega

include a in
theorem intake_lower60 {j:K} (hj:j∈U) (δ:ℕ) {credit fee:ℕ}
 (many:4*1477540+credit≤(∑i∈fitsProjective47 D (P j) (S j*t) t,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee):
 2*(4*1048575+cost D)+4*1477540+credit+8*(S j*t).natDegree ≤
    intake60 D (4*1048575+cost D+δ) (Graph47.strip44 D r t) (P j) (S j*t)+
    2*(4*r.natDegree+u.natDegree+5*t.natDegree)+4*(ℓ+Tloss47 D t)+fee:=by
 let W:=Graph47.strip44 D r t
 let F:=fitsProjective47 D (P j) (S j*t) t
 let B (v:L):=if (μ (P j)).eval v=centre60 D v*(μ (S j*t)).eval v then feeAt60 D v else 0
 have inc:F.image x⊆W:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  exact (a.strip_hit44 hj hi).1
 have p (i:I) (hi:i∈F):unitFee60 D i≤B (x i):=by
  have he:=(Finset.mem_filter.mp hi).2.2
  have hit:(μ (P j)).eval (x i)=centre60 D (x i)*(μ (S j*t)).eval (x i):=by
   rw[centre60,x_inj.extend_apply]
   change ((P j).map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)*((S j*t).map ι).eval (ι (BinaryIRSProfile.domain i))
   rw[eval_map_apply,eval_map_apply,he,map_mul]
  rw[show B (x i)=unitFee60 D i by unfold B;rw[ite_eq_left hit,feeAt60,x_inj.extend_apply]]
 have s₁:(∑i∈F,B (x i))≤∑v∈W,B v:=by
  rw[←Finset.sum_image x_inj.injOn]
  exact Finset.sum_le_sum_of_subset inc
 have p₁:=Finset.sum_le_sum p
 change 4*1477540+credit≤(∑i∈F,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee at many
 have pay:4*1477540+credit≤(∑v∈W,B v)+4*(ℓ+Tloss47 D t)+fee:=by omega
 have deg:=natDegree_le_of_dvd a.gt a.tn
 have db:(∑v∈W,r51 D (P j) (S j*t) v)+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
    (liftH D (P j) (S j*t)).natDegree:=a.strip_debit44 hj
 unfold intake60 skyMass60 bill60
 rw[image60 D (P j) (S j*t) (a.qn hj),coe_mapRingHom,natDegree_map,natDegree_map,
     Finset.sum_add_distrib,←Finset.mul_sum]
 unfold W B at pay
 rw[coe_mapRingHom] at pay
 unfold W at db
 omega
