import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSeven51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertFiber51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushRank51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushFinish51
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
set_option maxHeartbeats 420000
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
variable {A g':BiPoly L} {W H G J m e:ℕ}
include NL in
theorem collect44 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ix:ℕ)
    (sh:Sheet (1048575+ix) G J m e g' A R S')
    (room:2*m+14≤ e)
    (bj:2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)≤ J+2)
    (eq:∀i,let y:=ψ (R i)/ψ (S' i)
          V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
          V(y) A=(V(y) g')^2*(V(y) (D.f1.map μ))^3*dL.d2 y)
    (hits:∀i,hasHits D T (R i) (S' i)):
    ∃k:ℝ,(Fintype.card ι':ℝ)*farQuota51 D T m e≤ k ∧
       ∀s:ℝ,(m = 1 → e = 16 → 0 ≤ s ∧ s*Fintype.card ι'≤19)→2*s*(4*massV G m S'+k)≤8*((e:ℝ)*G+m*J-m*e*(↑(1048575+ix:ℕ):ℝ))+
         farOutlay51 D m e+s^2*(2*massV G m S'+k+areaD (1048575+ix) S'):=by
   let W:=spots ∪ Finset.univ.biUnion (fun i=>(form g' m (R i) (S' i)).roots.toFinset)
   have inc:spots⊆W:=Finset.subset_union_left
   have roots (i:ι'):(form g' m (R i) (S' i)).roots.toFinset⊆W:=
      (Finset.subset_biUnion_of_mem (fun j=>(form g' m (R j) (S' j)).roots.toFinset)
        (Finset.mem_univ i)).trans Finset.subset_union_right
   obtain ⟨hd,fd,hc,_⟩:=capNative51 ct ix
   have rank:=grid_rank D (rankNative51 ct cap)
   have corr:=sh.pay_all NL (target D) (cell D) hd fd room hc bj eq rank
   have cov:=sh.cover_all (target D) (cell D)
   by_cases l:m=1∧e=16
   · obtain ⟨rfl,rfl⟩:=l
     simp only [farQuota51,farOutlay51,and_self,↓reduceIte]
     refine ⟨_,sum_quota7 inc hits,?_⟩
     intro s ok
     have h:=sh.lift7Bill W roots (target D) (cell D) s (ok trivial trivial).1 (ok trivial trivial).2 corr
     rw [sum_fee7 inc D] at h
     exact h
   simp only [farQuota51,farOutlay51,l,↓reduceIte]
   refine ⟨_,sum_quota inc hits,?_⟩
   intro s _
   have h:=sh.global_bill W roots (wage R S' (target D) (cell D)) (wageCost (cell D)) s
      (fun x _=>corr x) (fun x _=>cov x)
   rw [sum_fee inc D] at h
   exact h
#print axioms collect44
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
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
set_option maxHeartbeats 420000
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
theorem projectHeight44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (320+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (strong:let D:=(x.d u.z u.hz.mem).D
            ∀y∈U,1478821≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
                (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (ad:a.natDegree≤55) (bd:A.natDegree≤124) (tu:cost (x.d u.z u.hz.mem).D≤305000)
    (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3):
    let D:=(x.d u.z u.hz.mem).D
    let W:=1048575+Roof47.excess v u.z
    let H:=4*W+cost D
    ∃ (m e G J n:ℕ) (b k:ℝ),
      3498600≤ n∧m≤55∧2*m+14≤ e∧e≤2*m+15∧(e=2*m+15→ m*W+591000≤ G) ∧
      (m=0→ a.natDegree=0∧A.natDegree≤15∧(a.coeff 0).natDegree≤ G)∧m*W≤ G ∧
      2*G+3*H+W≤ J+2∧J+1≤2*G+3*H+W∧0≤ b ∧
      b≤(n:ℝ)*((p.r u.z).natDegree+v.t.natDegree:ℝ) ∧
      (n:ℝ)*farQuota51 D v.t m e≤ k ∧
      ∀s:ℝ,(m = 1 → e = 16 → 0 ≤ s ∧ s*n≤19)→let t:ℝ:=(n:ℝ)*G+m*b;
            2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*W)+farOutlay51 D m e+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*W+2*b)):=by
   intro D W H
   obtain ⟨Y₀,ny,R,S',c,sh,bd',eq,hits⟩:=u.sheet44 N NL x U sub inj M pr strong V sv many A a recov ad bd tu
   obtain ⟨k,kl,bill⟩:=collect44 NL ct cap (Roof47.excess v u.z) sh c.low c.ge eq hits
   let b:=∑i,((S' i).natDegree:ℝ)
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   refine ⟨c.d,c.e,c.G,c.J,Fintype.card ↥Y₀,b,k,?_,c.dm,c.low,c.high,c.bg,?_,c.lead,c.ge,c.le,
       ?_,?_,kl,bill⟩
   · rw [Fintype.card_coe];exact ny
   · intro h
     have a₀:=c.gd
     have b₀:=c.bd.trans c.high
     rw [natDegree_map_eq_of_injective mi,h] at a₀ b₀
     refine ⟨Nat.eq_zero_of_le_zero a₀,b₀,?_⟩
     by_cases n:a.coeff 0=0
     · rw [n,natDegree_zero];exact Nat.zero_le _
     have n':(a.map μ).coeff 0≠0:=by
       rw [coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr n
     have z:=c.gc 0 n'
     rw [coeff_map,zero_mul,add_zero] at z
     change ((a.coeff 0).map ι).natDegree≤_ at z
     rwa [natDegree_map_eq_of_injective (ι).injective] at z
   · exact Finset.sum_nonneg fun i _=>Nat.cast_nonneg _
   have t (i:↥Y₀):((S' i).natDegree:ℝ)≤((p.r u.z).natDegree:ℝ)+v.t.natDegree:=by
      exact_mod_cast bd' i
   have h:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t i
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
   exact h
#print axioms projectHeight44
end
section
include N NL in
theorem project44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (320+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (strong:let D:=(x.d u.z u.hz.mem).D
            ∀y∈U,1478821≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
                (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (ad:a.natDegree≤55) (bd:A.natDegree≤124) (tu:cost (x.d u.z u.hz.mem).D≤305000)
    (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3):
    let D:=(x.d u.z u.hz.mem).D
    let W:=1048575+Roof47.excess v u.z
    let H:=4*W+cost D
    ∃ (m e G J n:ℕ) (b k:ℝ),
      3498600≤ n∧m≤55∧2*m+14≤ e∧e≤2*m+15∧(e=2*m+15→ m*W+591000≤ G) ∧
      (m=0→ a.natDegree=0∧A.natDegree≤15)∧m*W≤ G ∧
      2*G+3*H+W≤ J+2∧J+1≤2*G+3*H+W∧0≤ b ∧
      b≤(n:ℝ)*((p.r u.z).natDegree+v.t.natDegree:ℝ) ∧
      (n:ℝ)*farQuota51 D v.t m e≤ k ∧
      ∀s:ℝ,(m = 1 → e = 16 → 0 ≤ s ∧ s*n≤19)→let t:ℝ:=(n:ℝ)*G+m*b;
            2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*W)+farOutlay51 D m e+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*W+2*b)):=by
   intro D W H
   obtain ⟨Y₀,ny,R,S',c,sh,bd',eq,hits⟩:=u.sheet44 N NL x U sub inj M pr strong V sv many A a recov ad bd tu
   obtain ⟨k,kl,bill⟩:=collect44 NL ct cap (Roof47.excess v u.z) sh c.low c.ge eq hits
   let b:=∑i,((S' i).natDegree:ℝ)
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   refine ⟨c.d,c.e,c.G,c.J,Fintype.card ↥Y₀,b,k,?_,c.dm,c.low,c.high,c.bg,?_,c.lead,c.ge,c.le,
       ?_,?_,kl,bill⟩
   · rw [Fintype.card_coe];exact ny
   · intro h
     have a₀:=c.gd
     have b₀:=c.bd.trans c.high
     rw [natDegree_map_eq_of_injective mi,h] at a₀ b₀
     exact ⟨Nat.eq_zero_of_le_zero a₀,b₀⟩
   · exact Finset.sum_nonneg fun i _=>Nat.cast_nonneg _
   have t (i:↥Y₀):((S' i).natDegree:ℝ)≤((p.r u.z).natDegree:ℝ)+v.t.natDegree:=by
      exact_mod_cast bd' i
   have h:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t i
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
   exact h
#print axioms project44
end
section

set_option maxHeartbeats 2400000
theorem forceSmall51 {D:KerD45Data} {r T:K[X]} {ix:ℕ}
    (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
    (price:2400*cost D+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425 ∧
          2400*cost D+30000*D.n0+15600*D.n1+64000*r.natDegree+64000*T.natDegree+
          36000*ix+40000*Tloss47 D T<902846800)
    (m e G J n:ℕ) (b k:ℝ)
    (nn:3498600≤ n) (mu:m≤55) (em:2*m+14≤ e) (eu:e≤2*m+15)
    (eg:e=2*m+15→ m*(1048575+ix)+591000≤ G) (gl:m*(1048575+ix)≤ G)
    (ju:J+1≤2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)) (bl:0≤ b)
    (bu:b≤(n:ℝ)*(r.natDegree+T.natDegree:ℝ))
    (kl:(n:ℝ)*farQuota51 D T m e≤ k)
    (bill:∀s:ℝ,(m = 1 → e = 16 → 0 ≤ s ∧ s*n≤19)→let t:ℝ:=(n:ℝ)*G+m*b
            2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*(1048575+ix))+farOutlay51 D m e+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*(1048575+ix)+2*b))):
    m=0:=by
   by_contra mn
   have p:2400*(cost D:ℝ)+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425:=by exact_mod_cast price.1
   have tl:287600≤(cost D:ℝ):=by exact_mod_cast fund.tlo
   have p':2400*(cost D:ℝ)+30000*D.n0+15600*D.n1+64000*r.natDegree+64000*T.natDegree+
          36000*ix+40000*Tloss47 D T<902846800:=by exact_mod_cast price.2
   have tl':(cost D:ℝ)≤305000:=by exact_mod_cast fund.thi
   refine finish502 (cost D) (1048575+ix) ((r.natDegree:ℝ)+T.natDegree) G J m e (farQuota51 D T m e)
       (farOutlay51 D m e) n b k tl' (by positivity) (by exact_mod_cast Nat.add_le_add_left fund.ilo 1048575)
       (by positivity) (by exact_mod_cast fund.mix)
       ?_ ?_ (by exact_mod_cast nn) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr mn)
       (by exact_mod_cast mu) ?_ (by exact_mod_cast gl) (by exact_mod_cast ju) bl bu kl ?_
   · unfold farQuota51 quota
     split<;>linarith only [p,tl,Nat.cast_nonneg (α:=ℝ) ix,Nat.cast_nonneg (α:=ℝ) r.natDegree,
       Nat.cast_nonneg (α:=ℝ) T.natDegree,Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
       Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
   · unfold farQuota51 quota
     split<;>linarith only [Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
       Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
   · by_cases eq:e=2*m+15
     · refine Or.inr ⟨by exact_mod_cast eq,by exact_mod_cast eg eq,?_⟩
       simp only [farQuota51,farOutlay51,show ¬(m=1∧e=16) by omega,↓reduceIte,quota,outlay]
       linarith only [p']
     have ex:e=2*m+14:=by omega
     refine Or.inl ⟨by exact_mod_cast ex,?_⟩
     by_cases sm:m=1
     · simp only [farQuota51,farOutlay51,show m=1∧e=16 by omega,and_self,Nat.cast_one,↓reduceIte,quota,outlay]
       linarith only [p]
     simp only [farQuota51,farOutlay51,sm,false_and,↓reduceIte,quota,outlay]
     linarith only [p,tl,show 2≤(m:ℝ) by exact_mod_cast (show 2 ≤ m by omega),
        Nat.cast_nonneg (α:=ℝ) ix,Nat.cast_nonneg (α:=ℝ) r.natDegree,
        Nat.cast_nonneg (α:=ℝ) T.natDegree,Nat.cast_nonneg (α:=ℝ) D.n0,
        Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
   · intro s ok
     exact bill s (fun hm he=>ok (by exact_mod_cast hm) (by exact_mod_cast he))
#print axioms forceSmall51
end
section

set_option maxHeartbeats 2400000
theorem drop51 {D:KerD45Data} {r T:K[X]} {ix:ℕ}
    (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
    (price:2400*cost D+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425 ∧
          2400*cost D+30000*D.n0+15600*D.n1+64000*r.natDegree+64000*T.natDegree+
          36000*ix+40000*Tloss47 D T<902846800)
    (m e G J n:ℕ) (b k:ℝ)
    (nn:3498600≤ n) (mu:m≤55) (em:2*m+14≤ e) (eu:e≤2*m+15)
    (eg:e=2*m+15→ m*(1048575+ix)+591000≤ G) (gl:m*(1048575+ix)≤ G)
    (ju:J+1≤2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)) (bl:0≤ b)
    (bu:b≤(n:ℝ)*(r.natDegree+T.natDegree:ℝ))
    (kl:(n:ℝ)*farQuota51 D T m e≤ k)
    (bill:∀s:ℝ,(m = 1 → e = 16 → 0 ≤ s ∧ s*n≤19)→let t:ℝ:=(n:ℝ)*G+m*b
            2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*(1048575+ix))+farOutlay51 D m e+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*(1048575+ix)+2*b))):
    m=0∧G≤1000000:=by
   have h:=forceSmall51 fund price m e G J n b k nn mu em eu eg gl ju bl bu kl bill
   subst m
   simp only [farQuota51,farOutlay51,zero_ne_one,false_and,↓reduceIte] at kl bill
   have p:2400*(cost D:ℝ)+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425:=by exact_mod_cast price.1
   have tl:287600≤(cost D:ℝ):=by exact_mod_cast fund.tlo
   have be:b≤(n:ℝ)*1800:=bu.trans (mul_le_mul_of_nonneg_left
     (by exact_mod_cast fund.mix) (Nat.cast_nonneg _))
   have en:(e:ℝ)≤15:=by exact_mod_cast eu
   refine ⟨rfl,?_⟩
   suffices s:(G:ℝ)≤1000000 by exact_mod_cast s
   apply scale514 (1048575+ix) G (quota D T) (outlay D) n b k
     (by positivity) (by exact_mod_cast Nat.add_le_add_left fund.ilo 1048575) bl be
     _ _ _ (by exact_mod_cast nn) (by positivity) kl
   · have l:=bill (18/(n:ℝ)) (by intros;omega)
     simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at l
     linarith only [l,mul_le_mul_of_nonneg_right en (Nat.cast_nonneg (α:=ℝ) G)]
   · unfold quota
     linarith only [p,tl,Nat.cast_nonneg (α:=ℝ) ix,Nat.cast_nonneg (α:=ℝ) r.natDegree,
       Nat.cast_nonneg (α:=ℝ) T.natDegree,Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
       Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
   · unfold quota
     linarith only [Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
       Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
   · unfold outlay
     linarith only [Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1]
#print axioms drop51
end
section
include N NL in
theorem mounted44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (320+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (strong:let D:=(x.d u.z u.hz.mem).D
            ∀y∈U,1478821≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
                (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (hq:q=1∨q=2) (ad:a.natDegree≤55) (bd:A.natDegree≤124)
    (fund:Funds44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (Roof47.excess v u.z))
    (price:let D:=(x.d u.z u.hz.mem).D
           2400*cost D+26200*D.n0+8160*D.n1+51042*(p.r u.z).natDegree+51042*v.t.natDegree+
           30281*Roof47.excess v u.z+36200*Tloss47 D v.t<809691425 ∧
           2400*cost D+30000*D.n0+15600*D.n1+64000*(p.r u.z).natDegree+64000*v.t.natDegree+
           36000*Roof47.excess v u.z+40000*Tloss47 D v.t<902846800)
    (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
    {s:KerD45Syzygy (x.d u.z u.hz.mem).D} (t:Twin s):
    Nonempty (Survey (x.d u.z u.hz.mem).D v.t (Roof47.excess v u.z) (p.r u.z).natDegree
      dL (a.map μ) (A.map μ)):=by
   obtain ⟨m,e,G,J,n,b,k,nn,mu,em,eu,eg,lo,gl,_,ju,bl,bu,kl,bill⟩:=
      u.projectHeight44 N NL x U sub inj M pr strong V sv many A a recov ad bd fund.thi ct cap
   push_cast at bill
   obtain ⟨z,h⟩:=drop51 fund price m e G J n b k nn mu em eu eg gl ju bl bu kl bill
   obtain ⟨ad',bd',sz⟩:=lo z
   exact u.survey44 N NL x U sub inj M pr strong V sv many A a recov hq ad' bd' (sz.trans h)
      fund.thi ct cap t
#print axioms mounted44
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
