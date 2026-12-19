import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSeven51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushFinish51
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
set_option maxHeartbeats 420000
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
theorem collect44 {ℓ:ℕ} {r:K[X]} (rc:IsCoprime r Ndom) (hle:ℓ≤D.n0) (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ix:ℕ)
  (sh:Sheet (1048575+ix) G J m e g' A R S')
  (room:2*m+14≤ e) (top:e≤2*m+15)
  (bj:2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)≤ J+2)
  (eq:∀i,let y:=ψ (R i)/ψ (S' i)
     V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
     V(y) A=(V(y) g')^2*(V(y) (D.f1.map μ))^3*dL.d2 y)
  (sd:Shared54 (μ r) (D.f1.map μ) R S')
  (hits:∀i,hasHits D T (R i) (S' i) ℓ):
  ∃k:ℝ,(Fintype.card ι':ℝ)*farQuota51 D T m e ℓ r.natDegree≤ k ∧
    ∀s:ℝ,(m=1 → 0 ≤ s∧s*Fintype.card ι'≤centerCap52 e)→(m=2→0≤s∧s*Fintype.card ι'≤capTwo54 e)→2*s*(4*massV G m S'+k)≤8*((e:ℝ)*G+m*J-m*e*(↑(1048575+ix:ℕ):ℝ))+
     farOutlay51 D m e r.natDegree+s^2*(2*massV G m S'+k+areaD (1048575+ix) S'):=by
  let W:=(spots ∪ Finset.univ.biUnion (fun i=>(form g' m (R i) (S' i)).roots.toFinset)) ∪ (μ r).roots.toFinset
  have incR:(μ r).roots.toFinset⊆W:=Finset.subset_union_right
  have inc:spots⊆W:=Finset.subset_union_left.trans Finset.subset_union_left
  have roots (i:ι'):(form g' m (R i) (S' i)).roots.toFinset⊆W:=
   (Finset.subset_biUnion_of_mem (fun j=>(form g' m (R j) (S' j)).roots.toFinset)
    (Finset.mem_univ i)).trans (Finset.subset_union_right.trans Finset.subset_union_left)
  obtain ⟨hd,fd,hc,_⟩:=capNative51 ct ix
  have rank:=grid_rank D (rankNative51 ct cap)
  have corr:=sh.pay_all NL (target D) (cell D) hd fd room hc bj eq rank
  have cov:=sh.cover_all (target D) (cell D)
  by_cases l:m=1
  ·subst m
   have ee:e=16∨e=17:=by omega
   simp only [farQuota51,farOutlay51,↓reduceIte]
   have free (x:L) (hr:(μ r).eval x=0):cell D x=0:=by
    apply off_cell
    rintro ⟨i,rfl⟩
    change (r.map ι).eval (ι (BinaryIRSProfile.domain i))=0 at hr
    rw [eval_map_apply] at hr
    exact grid_unit47 rc i ((_root_.map_eq_zero_iff ι (ι).injective).mp hr)
   have dr:(μ r).natDegree=r.natDegree:=natDegree_map ι
   refine ⟨massK W (earn54 (μ r) (wage R S' (target D) (lift8 (cell D)))),?_,?_⟩
   ·rw [sumEarn54 W incR,dr,mul_add]
    exact add_le_add (sum_quota8 inc hits) le_rfl
   intro s ok _
   have h:=sh.earn54Bill ee W roots (target D) (cell D) s (ok trivial).1 (ok trivial).2 corr sd NL hd
    (fun i=>(eq i).2) free
   dsimp only at h
   rw [sumFee54 W incR,dr,sum_fee8 inc D] at h
   exact h
  have ub:∀i,hasHits D T (R i) (S' i):=fun i=>le_trans (hits i) (Nat.add_le_add_right (Nat.add_le_add_left hle _) _)
  by_cases k:m=2
  ·subst m
   have ee:e=18∨e=19:=by omega
   simp only [farQuota51,farOutlay51,show (2:ℕ)≠1 by decide,↓reduceIte]
   have v:=sum_quota6 (D:=D) (R:=R) (S':=S') (T:=T) inc ub
   rw [show (10*(1478581-(D.n0:ℝ)-Tloss47 D T)-4*D.n1)=quota D T+2*D.n1 by unfold quota;ring] at v
   refine ⟨_,v,?_⟩
   intro s _ ok
   have h:=sh.lift6Bill ee W roots (target D) (cell D) s (ok trivial).1 (ok trivial).2 corr
   rw [sum_fee6 inc D] at h
   exact h
  simp only [farQuota51,farOutlay51,l,k,↓reduceIte]
  refine ⟨_,sum_quota (D:=D) (R:=R) (S':=S') (T:=T) inc ub,?_⟩
  intro s _ _
  have h:=sh.global_bill W roots (wage R S' (target D) (cell D)) (wageCost (cell D)) s
   (fun x _=>corr x) (fun x _=>cov x)
  rw [sum_fee inc D] at h
  exact h
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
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
section
include N NL in
theorem projectHeight44 {ℓ:ℕ} (x:Pin f w g P Az) (hle:ℓ≤(x.d u.z u.hz.mem).D.n0)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (560+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1478581≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (ad:a.natDegree≤55) (bd:A.natDegree≤124) (tu:cost (x.d u.z u.hz.mem).D≤313600)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3):
  let D:=(x.d u.z u.hz.mem).D
  let W:=1048575+Roof47.excess v u.z
  let H:=4*W+cost D
  ∃ (m e G J n:ℕ) (b k:ℝ),
   3498600≤ n∧m≤55∧2*m+14≤ e∧e≤2*m+15∧(e=2*m+15→ m*W+578000≤ G) ∧
   (m=0→ a.natDegree=0∧A.natDegree≤15∧(a.coeff 0).natDegree≤ G)∧m*W≤ G ∧
   2*G+3*H+W≤ J+2∧J+1≤2*G+3*H+W∧0≤ b ∧
   b≤(n:ℝ)*(((p.r u.z).natDegree+v.t.natDegree-limit:ℕ):ℝ) ∧
   (n:ℝ)*farQuota51 D v.t m e ℓ (p.r u.z).natDegree≤ k ∧
   ∀s:ℝ,(m=1 → 0 ≤ s∧s*n≤centerCap52 e)→(m=2→0≤s∧s*n≤capTwo54 e)→let t:ℝ:=(n:ℝ)*G+m*b;
      2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*W)+farOutlay51 D m e (p.r u.z).natDegree+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*W+2*b)):=by
  intro D W H
  obtain ⟨Y₀,ny,R,S',c,sh,bd',eq,hits,sd⟩:=u.sheet44 N NL x U sub inj M limit cut pr strong V sv many A a recov ad bd tu
  obtain ⟨k,kl,bill⟩:=collect44 NL pr.rc hle ct cap (Roof47.excess v u.z) sh c.low c.high c.ge eq sd hits
  let b:=∑i,((S' i).natDegree:ℝ)
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  refine ⟨c.d,c.e,c.G,c.J,Fintype.card ↥Y₀,b,k,?_,c.dm,c.low,c.high,c.bg,?_,c.lead,c.ge,c.le,
    ?_,?_,kl,bill⟩
  ·rw [Fintype.card_coe];exact ny
  ·intro h
   have a₀:=c.gd
   have b₀:=c.bd.trans c.high
   rw [natDegree_map_eq_of_injective mi,h] at a₀ b₀
   refine ⟨Nat.eq_zero_of_le_zero a₀,b₀,?_⟩
   by_cases n:a.coeff 0=0
   ·rw [n,natDegree_zero];exact Nat.zero_le _
   have n':(a.map μ).coeff 0≠0:=by
    rw [coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr n
   have z:=c.gc 0 n'
   rw [coeff_map,zero_mul,add_zero] at z
   change ((a.coeff 0).map ι).natDegree≤_ at z
   rwa [natDegree_map_eq_of_injective (ι).injective] at z
  ·exact Finset.sum_nonneg fun i _=>Nat.cast_nonneg _
  have t (i:↥Y₀):((S' i).natDegree:ℝ)≤(((p.r u.z).natDegree+v.t.natDegree-limit:ℕ):ℝ):=by
   exact_mod_cast bd' i
  have h:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h
end
section
end
section
set_option maxHeartbeats 2400000
theorem forceSmall51 {D:KerD45Data} {r T:K[X]} {ix limit ℓ:ℕ}
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (price:Prices52 (cost D) D.n0 D.n1 (r.natDegree+T.natDegree-limit) ix (Tloss47 D T) ℓ r.natDegree)
  (m e G J n:ℕ) (b k:ℝ)
  (nn:3498600≤ n) (mu:m≤55) (em:2*m+14≤ e) (eu:e≤2*m+15)
  (eg:e=2*m+15→ m*(1048575+ix)+578000≤ G) (gl:m*(1048575+ix)≤ G)
  (ju:J+1≤2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)) (bl:0≤ b)
  (bu:b≤(n:ℝ)*((r.natDegree+T.natDegree-limit:ℕ):ℝ))
  (kl:(n:ℝ)*farQuota51 D T m e ℓ r.natDegree≤ k)
  (bill:∀s:ℝ,(m=1 → 0 ≤ s∧s*n≤centerCap52 e)→(m=2→0≤s∧s*n≤capTwo54 e)→let t:ℝ:=(n:ℝ)*G+m*b
      2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*(1048575+ix))+farOutlay51 D m e r.natDegree+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*(1048575+ix)+2*b))):
  m=0:=by
  by_contra mn
  let r₀:=r.natDegree+T.natDegree-limit
  have rm:r₀≤2750:=(Nat.sub_le _ _).trans (fund.mix.trans (by decide))
  have p:10*(D.n0:ℝ)+6*D.n1+10*Tloss47 D T≤138000:=by exact_mod_cast price.small
  have tl':(cost D:ℝ)≤313600:=by exact_mod_cast (show cost D≤313600 from fund.thi.trans (by decide))
  have im:ix≤1160:=fund.ilo.trans (by decide)
  have lm:(ℓ:ℝ)≤D.n0:=by exact_mod_cast price.capMass
  have zn:44*(D.n1:ℝ)≤8*quota D T-104*(1048575+(ix:ℝ))-24*cost D+8-128*r₀-44000:=by
   have a:24*(cost D:ℝ)+80*D.n0+92*D.n1+128*r₀+104*ix+80*Tloss47 D T≤9190688:=by
    exact_mod_cast price.gain
   unfold quota
   linarith only [a]
  refine finish502 (cost D) (1048575+ix) r₀ G J m e (farQuota51 D T m e ℓ r.natDegree)
    (farOutlay51 D m e r.natDegree) n b k tl' (by positivity) (by exact_mod_cast Nat.add_le_add_left im 1048575)
    (by positivity) (by exact_mod_cast rm)
    ?_ ?_ (by exact_mod_cast nn) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr mn)
    (by exact_mod_cast mu) ?_ (by exact_mod_cast gl) (by exact_mod_cast ju) bl bu kl ?_
  ·unfold farQuota51 quota
   split_ifs<;>linarith only [p,lm,Nat.cast_nonneg (α:=ℝ) D.n1,Nat.cast_nonneg (α:=ℝ) r.natDegree]
  ·have bz:(r.natDegree:ℝ)≤2750:=by exact_mod_cast fund.blo
   unfold farQuota51 quota
   split_ifs<;>linarith only [bz,Nat.cast_nonneg (α:=ℝ) ℓ,Nat.cast_nonneg (α:=ℝ) D.n0,
    Nat.cast_nonneg (α:=ℝ) D.n1,Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
  ·by_cases eq:e=2*m+15
   ·refine Or.inr ⟨by exact_mod_cast eq,by exact_mod_cast eg eq,?_⟩
    by_cases sm:m=1
    ·have pr:9600*(cost D:ℝ)+156400*ℓ+19200*D.n1+243202*r₀+
      138321*ix+156400*Tloss47 D T<3331241025+40000*D.n0+43320*r.natDegree:=by exact_mod_cast price.second
     refine .inl ⟨by exact_mod_cast sm,?_⟩
     simp only [farQuota51,farOutlay51,sm,↓reduceIte,quota,outlay]
     linarith only [pr]
    have pr:4800*(cost D:ℝ)+38000*D.n0+16000*D.n1+76800*r₀+
      46400*ix+48000*Tloss47 D T<1801950800:=by exact_mod_cast price.secondLarge
    have ge:2≤(m:ℝ):=by exact_mod_cast (show 2≤m by omega)
    refine .inr ⟨ge,?_⟩
    by_cases two:m=2
    ·simp only [farQuota51,farOutlay51,sm,↓reduceIte,two,show (2:ℕ)≠1 by decide,quota,outlay]
     push_cast
     linarith only [pr]
    have big:3≤(m:ℝ):=by exact_mod_cast (show 3≤m by omega)
    have grow:=mul_nonneg (sub_nonneg.mpr big) (le_trans (by positivity) zn)
    simp only [farQuota51,farOutlay51,sm,two,↓reduceIte,quota,outlay]
    unfold quota at grow zn
    linarith only [pr,grow,zn]
   have ex:e=2*m+14:=by omega
   refine Or.inl ⟨by exact_mod_cast ex,?_⟩
   by_cases sm:m=1
   ·have pr:2400*(cost D:ℝ)+36200*ℓ+4800*D.n1+51042*r₀+
      30281*ix+36200*Tloss47 D T<801003425+10000*D.n0+9960*r.natDegree:=by exact_mod_cast price.first
    simp only [farQuota51,farOutlay51,sm,Nat.cast_one,↓reduceIte,quota,outlay]
    linarith only [pr]
   have pr:4800*(cost D:ℝ)+34200*D.n0+14480*D.n1+63842*r₀+
      40681*ix+44200*Tloss47 D T<1720072225:=by exact_mod_cast price.firstLarge
   by_cases two:m=2
   ·simp only [farQuota51,farOutlay51,sm,↓reduceIte,two,show (2:ℕ)≠1 by decide,quota,outlay]
    push_cast
    linarith only [pr]
   have big:3≤(m:ℝ):=by exact_mod_cast (show 3≤m by omega)
   have grow:=mul_nonneg (sub_nonneg.mpr big) (le_trans (by positivity) zn)
   simp only [farQuota51,farOutlay51,sm,two,↓reduceIte,quota,outlay]
   unfold quota at grow zn
   linarith only [pr,grow,zn,Nat.cast_nonneg (α:=ℝ) D.n1]
  ·intro s ok ok2
   refine bill s (fun hm=>?_) (fun hm=>?_)
   ·have d:=ok (by exact_mod_cast hm)
    unfold centerCap52
    by_cases ex:e=16
    ·rw [if_pos ex]
     rwa [if_pos (by exact_mod_cast ex:(e:ℝ)=16)] at d
    rw [if_neg ex]
    rwa [if_neg (by exact_mod_cast ex:¬(e:ℝ)=16)] at d
   have d:=ok2 (by exact_mod_cast hm)
   unfold capTwo54
   by_cases ex:e=18
   ·rw [if_pos ex]
    rwa [if_pos (by exact_mod_cast ex:(e:ℝ)=18)] at d
   rw [if_neg ex]
   rwa [if_neg (by exact_mod_cast ex:¬(e:ℝ)=18)] at d
end
section
set_option maxHeartbeats 2400000
theorem drop51 {D:KerD45Data} {r T:K[X]} {ix limit ℓ:ℕ}
  (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
  (price:Prices52 (cost D) D.n0 D.n1 (r.natDegree+T.natDegree-limit) ix (Tloss47 D T) ℓ r.natDegree)
  (m e G J n:ℕ) (b k:ℝ)
  (nn:3498600≤ n) (mu:m≤55) (em:2*m+14≤ e) (eu:e≤2*m+15)
  (eg:e=2*m+15→ m*(1048575+ix)+578000≤ G) (gl:m*(1048575+ix)≤ G)
  (ju:J+1≤2*G+3*(4*(1048575+ix)+cost D)+(1048575+ix)) (bl:0≤ b)
  (bu:b≤(n:ℝ)*((r.natDegree+T.natDegree-limit:ℕ):ℝ))
  (kl:(n:ℝ)*farQuota51 D T m e ℓ r.natDegree≤ k)
  (bill:∀s:ℝ,(m=1 → 0 ≤ s∧s*n≤centerCap52 e)→(m=2→0≤s∧s*n≤capTwo54 e)→let t:ℝ:=(n:ℝ)*G+m*b
      2*s*(4*t+k)≤8*((e:ℝ)*G+m*J-m*e*(1048575+ix))+farOutlay51 D m e r.natDegree+s^2*(2*t+k+((n:ℝ)-1)*((n:ℝ)*(1048575+ix)+2*b))):
  m=0∧G≤1000000:=by
  have h:=forceSmall51 fund price m e G J n b k nn mu em eu eg gl ju bl bu kl bill
  subst m
  simp only [farQuota51,farOutlay51,zero_ne_one,show (0:ℕ)≠2 by decide,↓reduceIte] at kl bill
  have p:10*(D.n0:ℝ)+6*D.n1+10*Tloss47 D T≤138000:=by exact_mod_cast price.small
  have rm:r.natDegree+T.natDegree-limit≤1700:=price.short
  have im:ix≤1160:=fund.ilo.trans (by decide)
  have be:b≤(n:ℝ)*1700:=bu.trans (mul_le_mul_of_nonneg_left
   (by exact_mod_cast rm) (Nat.cast_nonneg _))
  have en:(e:ℝ)≤15:=by exact_mod_cast eu
  refine ⟨rfl,?_⟩
  suffices s:(G:ℝ)≤1000000 by exact_mod_cast s
  apply scale514 (1048575+ix) G (quota D T) (outlay D) n b k
   (by positivity) (by exact_mod_cast Nat.add_le_add_left im 1048575) bl be
   _ _ _ (by exact_mod_cast nn) (by positivity) kl
  ·have l:=bill (18/(n:ℝ)) (by intro hh;cases hh) (by intro hh;cases hh)
   simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at l
   linarith only [l,mul_le_mul_of_nonneg_right en (Nat.cast_nonneg (α:=ℝ) G)]
  ·unfold quota
   linarith only [p]
  ·unfold quota
   linarith only [Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1,
    Nat.cast_nonneg (α:=ℝ) (Tloss47 D T)]
  ·unfold outlay
   linarith only [Nat.cast_nonneg (α:=ℝ) D.n0,Nat.cast_nonneg (α:=ℝ) D.n1]
end
section
include N NL in
theorem mounted44 {ℓ:ℕ} (x:Pin f w g P Az)
  (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
  (limit:ℕ) (cut:∀y∈U,limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (560+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,1478581≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
        (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
  (A a:BiPoly K)
  (recov:let D:=(x.d u.z u.hz.mem).D
      Recovered d D.f1 D.f0 A a 1300 V)
  (hq:q=1∨q=2) (ad:a.natDegree≤55) (bd:A.natDegree≤124)
  (fund:Funds44 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (Roof47.excess v u.z))
  (price:let D:=(x.d u.z u.hz.mem).D
      Prices52 (cost D) D.n0 D.n1 ((p.r u.z).natDegree+v.t.natDegree-limit)
       (Roof47.excess v u.z) (Tloss47 D v.t) ℓ (p.r u.z).natDegree)
  (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  {s:KerD45Syzygy (x.d u.z u.hz.mem).D} (t:Twin s):
  Nonempty (Survey (x.d u.z u.hz.mem).D v.t (Roof47.excess v u.z) ((p.r u.z).natDegree-limit)
   dL (a.map μ) (A.map μ)):=by
  obtain ⟨m,e,G,J,n,b,k,nn,mu,em,eu,eg,lo,gl,_,ju,bl,bu,kl,bill⟩:=
   u.projectHeight44 N NL x price.capMass U sub inj M limit cut pr strong V sv many A a recov ad bd (fund.thi.trans (by decide)) ct cap
  push_cast at bill
  obtain ⟨z,h⟩:=drop51 fund price m e G J n b k nn mu em eu eg gl ju bl bu kl bill
  obtain ⟨ad',bd',sz⟩:=lo z
  exact u.survey44 N NL x U sub inj M limit cut pr (fun y hy=>le_trans (strong y hy) (Nat.add_le_add_right (Nat.add_le_add_left price.capMass _) _)) V sv many A a recov hq ad' bd' (sz.trans h)
   (fund.thi.trans (by decide)) ct cap t
