import ProximityPrize.SubmissionBinaryLower.GapSelect51
import ProximityPrize.SubmissionBinaryLower.GapHits51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectSky51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPlans51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirrorGauge51
import ProximityPrize.SubmissionBinaryLower.DarbouxReflectNorm51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPay51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxChart51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTagQuad51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 11000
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

structure Ready44 (s:KerD45Syzygy D) (r t u:K[X]) (ix lossB gapB:ℕ):Prop where
  loss_le:lossB≤D.n0
  du:u.natDegree≤ r.natDegree
  funds:PoleFunds44 (cost D) r.natDegree t.natDegree ix
  reserve:2*(408*(22*(lossB+Tloss47 D t)+8*(u.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5)+
          2400*D.n3+168*(off s).card+2400*ix+100000)+poleDebit44 r.natDegree t.natDegree ix ≤
          poleGain44 (cost D) t.natDegree+2*(2280*t.natDegree+720*(EuclideanDomain.gcd t (D.gj 0)).natDegree+600*u.natDegree+
            2286*D.n0+580*D.n1+3412*Tloss47 D t)+13872*gapB
  limit:22*(D.n0+Tloss47 D t)+8*(u.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5≤39800
  time:22*(D.n0+Tloss47 D t)+8*(u.natDegree+(EuclideanDomain.gcd t (D.gj 0)).natDegree)+t.natDegree+5+cost D+
          4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree ≤120000+242163

def loss44 (D:KerD45Data) (t:K[X]) (lossB:ℕ):=320+lossB+Tloss47 D t
def debt44 (D:KerD45Data) (t u g:K[X]) (lossB:ℕ):=
    22*(lossB+Tloss47 D t)+8*(u.natDegree+g.natDegree)+t.natDegree+5
def chosenE (D:KerD45Data):=cost D-242163
def floor44 (D:KerD45Data) (t u g:K[X]) (lossB:ℕ):=
    5*1478821+2*chosenE D+debt44 D t u g lossB-120000

def amount44 (D:KerD45Data) (t u g:K[X]) (lossB gapB:ℕ):=
    44*1478821+8*chosenE D+17*gapB-(debt44 D t u g lossB+200)

variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ:ℕ} {s:KerD45Syzygy D}
variable {lossB gapB:ℕ}
variable (a:Graph47 D U P S r t u g ix (loss44 D t lossB)) (ok:Ready44 s r t u ix lossB gapB)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D t lossB) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
include a ok in
theorem tax44 (de:δ≤4*ix+2)
    (f:145*(F false).cost+263*(F true).cost+
           408*120*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)+
           408*(2286*D.n0+580*D.n1+3412*Tloss47 D t) ≤
        408*(3992*2097152+2400*D.n3+168*(off s).card+120*D.ResY.natDegree))
    (l:145*(R false).cost+263*(R true).cost+408*120*(D.ResY.natDegree+16*ix+4) ≤
        408*120*((20*1048575+9*cost D-4)+9*δ)):
   2*(145*((F false).cost+(R false).cost)+263*((F true).cost+(R true).cost)+408*408*(debt44 D t u g lossB+200))+
       408*poleDebit44 r.natDegree t.natDegree ix≤408*(2*foldBill44 (cost D) r.natDegree+poleGain44 (cost D) t.natDegree+13872*gapB):=by
   have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
     (fun e=>a.tn (EuclideanDomain.gcd_eq_zero_iff.mp e).1)
   have fee:=ok.reserve
   unfold debt44 foldBill44
   have blo:=ok.funds.blo
   clear * - gd de f l fee blo
   norm_num at f l fee ⊢
   have b:2400*r.natDegree≤10888410304+1080*cost D:=by omega
   have o:4≤20971500+9*cost D:=by omega
   zify [o,b] at gd de f l fee ⊢
   linarith only [gd,de,f,l,fee,Int.natCast_nonneg u.natDegree]

include a ok in
theorem debt_ok44:
    chosenE D+3*1478821=4*1048575+cost D ∧
    amount44 D t u g lossB gapB+(debt44 D t u g lossB+200)=44*1478821+8*chosenE D+17*gapB ∧
    debt44 D t u g lossB+200≤40000∧7359700≤ floor44 D t u g lossB:=by
   have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
     (fun e=>a.tn (EuclideanDomain.gcd_eq_zero_iff.mp e).1)
   have ll:=ok.loss_le
   have lim:=ok.limit
   have lo:=ok.funds.tlo
   unfold floor44 amount44 chosenE debt44
   omega
#print axioms tax44
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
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
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ:ℕ} {s:KerD45Syzygy D}
variable {lossB gapB:ℕ}
variable (a:Graph47 D U P S r t u g ix (loss44 D t lossB)) (ok:Ready44 s r t u ix lossB gapB)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D t lossB) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem band44 (de:δ≤4*ix+2) {j:K} (hj:j∈U):
   floor44 D t u g lossB≤ T j+J j∧T j+J j≤9015000:=by
   obtain ⟨A,R₀,_,h₀,k₀,e₀,_⟩:=q j hj
   obtain ⟨R₁,h₁,e₁,k₁,_⟩:=p j hj
   have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
     (fun e=>a.tn (EuclideanDomain.gcd_eq_zero_iff.mp e).1)
   have gzt:=natDegree_le_of_dvd a.gt a.tn
   have ll:=ok.loss_le
   have lim:=ok.time
   have lo:=ok.funds.tlo
   have hi:=ok.funds.thi
   have il:=ok.funds.ilo
   have b:=(a.base j hj).2.1
   rw [natDegree_mul (a.base j hj).1 a.tn] at h₁
   unfold floor44 chosenE debt44
   unfold loss44 at e₀
   omega
include a ok q p in
theorem window44 (de:δ≤4*ix+2) (many:59000000000≤ U.card):
   ∃ (V:Finset K) (Z₀:ℕ),V⊆U∧7000000≤ V.card ∧
     5*1478821+2*chosenE D+(debt44 D t u g lossB+200)≤ Z₀+120000∧Z₀≤12000000 ∧
     ∀j∈V,T j+J j≤ Z₀∧Z₀≤ T j+J j+200:=by
   let b:=floor44 D t u g lossB
   let k (j:K):=(T j+J j-b)/200
   have n:7359700≤ b:=(debt_ok44 a ok).2.2.2
   have ex (j:K) (hj:j∈U):k j∈Finset.range 8300:=by
     have ht:=band44 a ok q p de hj
     rw [Finset.mem_range]
     unfold k
     omega
   have bins:∃i∈Finset.range 8300,7000000<(U.filter (fun j=>k j=i)).card:=by
     by_contra! h
     have c:=Finset.sum_le_sum h
     rw [←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 8300) (f:=k)
       (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
     omega
   obtain ⟨i,hi,c⟩:=bins
   refine ⟨U.filter (fun j=>k j=i),b+200*i+200,Finset.filter_subset _ U,c.le,?_,?_,?_⟩
   · unfold b floor44;omega
   · have l:=Finset.mem_range.mp hi
     have low:b≤9015000:=by
       obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
       exact le_trans (band44 a ok q p de hj).1 (band44 a ok q p de hj).2
     omega
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   have low:b≤ T j+J j:=(band44 a ok q p de hj).1
   unfold k at e
   omega
#print axioms window44
end
section
include a ok q p in
theorem credit44 {j:K} (hj:j∈U) (save:(S j).natDegree+gapB≤r.natDegree) {Z₀:ℕ} (tr:T j+J j≤ Z₀∧Z₀≤ T j+J j+200)
    (plan:Bool):
    earns44 (F plan) (R plan) D.f1 D.f0 h' f' (r*t) (S j*t) dL (y j)
      (1048575+ix) (r.natDegree+t.natDegree) t.natDegree δ
      (if plan then amount44 D t u g lossB gapB+Z₀-(5*1478821+2*chosenE D) else amount44 D t u g lossB gapB) Z₀:=by
   obtain ⟨A,R₀,hm,h₀,k₀,e₀,p₀⟩:=q j hj
   obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
   let c:=r.natDegree-(S j).natDegree
   have b:=(a.base j hj).2.1
   have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
      rw [natDegree_mul (a.base j hj).1 a.tn]
      unfold c
      omega
   refine ⟨c,_,T j,_,J j,e,p₀ plan,p₁ plan,?_,tr.1⟩
   have l:=debt_ok44 a ok
   have bonus:gapB≤c:=by unfold c;omega
   clear * - tr hm h₀ h₁ e l bonus
   unfold loss44 at hm
   unfold debt44 at l
   cases plan <;> norm_num <;> omega
#print axioms credit44
end
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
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

section
include N NL in
theorem recoverGraph44 {lossB gapB:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
    (U:Finset K) (sub:U⊆u.V) (many:59000000000≤ U.card)
    (inj:Set.InjOn u.tag47 ↑U)
    (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y*v.t))
    (M G:K[X])
    (ct:ChartNative47 (x.d u.z u.hz.mem).D)
    (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
    (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
    (a:Graph47 (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
       (Roof47.excess v u.z) (loss44 (x.d u.z u.hz.mem).D v.t lossB))
    (save:∀y∈U,(E' y).natDegree+gapB≤(p.r u.z).natDegree)
    (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.ResY)
    (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) lossB gapB):
    let D:=(x.d u.z u.hz.mem).D
    ∃ V:Finset RatK,V⊆U.image u.tag47∧3500000≤ V.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤55∧A.natDegree≤124:=by
   intro D
   have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.tag47 y:=
     (u.cancel_eq44 (sub hy) (divs y hy)).1
   have dy (y:K) (hy:y∈U):E(u.tag47 y) D.f0=E(u.tag47 y) D.f1*d.d1 (u.tag47 y):=
     u.tagD51 N x (sub hy)
   have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
   obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s k clean u.tag47 eq dy
   obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a ct ne u.tag47 eq dy
   obtain ⟨W,Z₀,sw,nw,tr,zmax,pay⟩:=window44 a ok f top de many
   have m:(W.image u.tag47).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
   have b:=ok.funds.blo
   obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok
   have tax:=tax44 a ok de c₀ c₁
   have d₀:=fun (y:K) (hy:y∈W)=>credit44 a ok f top (sw hy) (save y (sw hy)) (pay y hy)
   obtain ⟨V,sv,nv,result⟩:=u.tagPlans44 N NL x ch W (sw.trans sub)
      (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) A (fun j=>E' j*v.t) (fun y hy=>divs y (sw hy))
      (fun y _=>dvd_mul_left _ _) δ h' f' view (b.trans (le_trans (show 2000≤1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
      (chosenE D) (amount44 D v.t M G lossB gapB) Z₀ (debt44 D v.t M G lossB+200) gapB
      ok.funds e₀ e₁ dl tr zmax tax
      (fun y hy=>by simpa only [Bool.false_eq_true,ite_false] using d₀ y hy false)
      (fun y hy=>by simpa only [ite_true] using d₀ y hy true)
   have sz:3500000≤ V.card:=Nat.le_of_mul_le_mul_left ((nw.trans_eq m.symm).trans nv) (by decide:0<2)
   exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
#print axioms recoverGraph44
end
section
include N NL in
theorem recover44 {lossB gapB:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
    (U:Finset K) (sub:U⊆u.V) (many:60000000000≤ U.card)
    (inj:Set.InjOn u.tag47 ↑U)
    (M:K[X])
    (ct:ChartNative47 (x.d u.z u.hz.mem).D)
    (tp:B6430Wall1R.TInput47 (x.d u.z u.hz.mem).D v.t)
    (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
    (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
    (res50:∀n:Projective47.Normal (x.d u.z u.hz.mem).D v.t,
        v.t^19*n.G^6∣(x.d u.z u.hz.mem).D.ResY)
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (320+lossB+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (pair:∀i∈U,∀l∈U,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i))
    (save:∀y∈U,gapB≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
    (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
    (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) lossB gapB):
    let D:=(x.d u.z u.hz.mem).D
    ∃ V:Finset RatK,V⊆U.image u.tag47∧3500000≤ V.card ∧
      ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤55∧A.natDegree≤124:=by
   intro D
   obtain ⟨W,sw,m,A,E',G,a,divs⟩:=normalize44 ct tp res50 pr pair
   have n:59000000000≤ W.card:=by have:=ok.funds.zlo;omega
   have di (y:K) (hy:y∈W):u.cancel44 y (A y) (E' y*v.t):=by
      obtain ⟨c,cn,cp,ea,eb⟩:=divs y hy
      refine ⟨c,cn,cp,ea,?_⟩
      change p.r y*v.t=_
      rw [eb,mul_assoc]
   have safe (y:K) (hy:y∈W):IsCoprime (E' y) D.ResY:=by
      obtain ⟨c,_,_,_,eb⟩:=divs y hy
      exact (clean y (sw hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
   have gain (y:K) (hy:y∈W):(E' y).natDegree+gapB≤(p.r u.z).natDegree:=by
      obtain ⟨c,cn,_,ea,eb⟩:=divs y hy
      let g:=EuclideanDomain.gcd (p.r y) (u.numer y)
      have d₁:g∣c*A y:=by rw [←ea];exact EuclideanDomain.gcd_dvd_right _ _
      have d₂:g∣c*E' y:=by rw [←eb];exact EuclideanDomain.gcd_dvd_left _ _
      obtain ⟨i,j,e⟩:=a.cop y hy
      have dg:g∣c:=by
        rw [←mul_one c,←e,mul_add,mul_left_comm c i,mul_left_comm c j]
        exact dvd_add (dvd_mul_of_dvd_right d₁ _) (dvd_mul_of_dvd_right d₂ _)
      have gg:= (save y (sw hy)).trans (natDegree_le_of_dvd dg cn)
      have eq:=u.same y (sub (sw hy))
      rw [eb,natDegree_mul cn (a.base y hy).1] at eq
      omega
   obtain ⟨V,sv,c,h⟩:=u.recoverGraph44 N NL x ch W (sw.trans sub) n (inj.mono (show (↑W:Set K)⊆↑U from sw))
       A E' di M G ct s k a gain safe ok
   exact ⟨V,sv.trans (Finset.image_mono _ sw),c,h⟩
#print axioms recover44
end
end LinearJet.Pencil.Reduced.Equiv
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
section
def point (i:I):L:=ι (BinaryIRSProfile.domain i)

def countSet (D:KerD45Data) (A B:L[X]):=
   Finset.univ.filter (fun i:I=>A.eval (point i)=ι (D.y i)*B.eval (point i))

def hasHits (D:KerD45Data) (T:K[X]) (hh:ℕ) (A B:L[X]):Prop:=
   1478821+hh≤((countSet D A B).filter fun i=>2≤D.k i).card+D.n0+D.n1 ∧
   1478821≤((countSet D A B).filter fun i=>D.k i≠0).card+D.n0+Tloss47 D T

theorem point_inj:Function.Injective point:=fun _ _ h=>
   BinaryIRSProfile.domain.injective ((ι).injective h)

set_option maxRecDepth 18000 in
theorem shrink {p q A B c T:K[X]} (D:KerD45Data)
    (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
    {hh:ℕ} (mh:hh≤ misses51 D p (q*T) T)
    (many:1478821≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D T):
    hasHits D T hh (A.map ι) (B.map ι):=by
   have sub:fitsProjective47 D p (q*T) T⊆countSet D (A.map ι) (B.map ι):=by
      intro i hi
      obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
      have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
          rw [eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
      rw [qb,eval_mul] at n
      rw [pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
      apply Finset.mem_filter.mpr
      refine ⟨m,?_⟩
      rw [point,eval_map_apply,eval_map_apply,←map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   obtain ⟨a,b⟩:=marked51 D p (q*T) T sub many
   exact ⟨(Nat.add_le_add_left mh _).trans a,b⟩
#print axioms shrink
end
section
include N NL in
theorem promote {h f A g:BiPoly K} {y:RatK} {p q:K[X]}
   (qn:q≠0) (eq:φ p=φ q*y)
   (dy:E(y) f=E(y) h*d.d1 y)
   (ok:E(y) g≠0∧E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
    let r:=ψ (μ p)/ψ (μ q)
    r=liftRat K L y ∧
    V(r) (g.map μ)≠0 ∧
    V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r ∧
    V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
   intro r
   have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
   have e:r=liftRat K L y:=by
     unfold r
     rw [←liftRat_map,←liftRat_map,←map_div₀,eq,mul_div_cancel_left₀ _ n]
   obtain ⟨e₁,e₂⟩:=liftRat_d12 N NL y
   rw [e,←liftRat_eval,←liftRat_eval,←liftRat_eval,←liftRat_eval,←e₁,←e₂,ok.2,dy]
   simp only [map_mul,map_pow]
   exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
#print axioms promote
end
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

def Marks51 (D:KerD45Data) (U:Finset K) (cc hh:ℕ):Prop:=
    ∀y∈U,cc≤(Motion48.gap u y).natDegree ∧ hh≤ misses51 D (u.numer y) (u.denom y) v.t ∧
      1478821≤(fitsProjective47 D (u.numer y) (u.denom y) v.t \ (Finset.univ.filter fun i=>D.k i=0)).card+
        D.n0+Tloss47 D v.t

theorem one44 {U:Finset K} {M:K[X]}
    {cc hh loss:ℕ} (marks:u.Marks51 D U cc hh)
    (pr:Projective47 D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) loss)
    (sub:U⊆u.V) {y:K} (hy:y∈U):
    ∃A B:K[X],IsCoprime A B∧B≠0∧φ A=φ B*u.tag47 y ∧
       A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree ∧
       B.natDegree≤(p.r u.z).natDegree-cc+v.t.natDegree ∧
       hasHits D v.t hh (A.map ι) (B.map ι):=by
   obtain ⟨A,B,c,pa,qb,cp⟩:=Sphere47.factor47 (u.numer y) (u.denom y) (u.dn (sub hy))
   have n:=u.dn (sub hy)
   rw [qb] at n
   have r:=pr.base y hy
   have k:IsCoprime (p.r u.z) c:=
      (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
   obtain ⟨eq,bn,ad⟩:=u.cancel_eq44 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
   refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (marks y hy).2.1 (marks y hy).2.2⟩
   have b:=Motion48.reducedBound51 u (sub hy) pa qb cp
   have:= (marks y hy).1
   omega
#print axioms one44
end
section
include N NL in
theorem sheet44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    {cc hh loss:ℕ} (marks:u.Marks51 (x.d u.z u.hz.mem).D U cc hh)
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) loss)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (ad:a.natDegree≤55) (bd:A.natDegree≤124) (tu:cost (x.d u.z u.hz.mem).D≤309126):
    let D:=(x.d u.z u.hz.mem).D
    let W:=1048575+Roof47.excess v u.z
    ∃Y₀:Finset K,3498600≤ Y₀.card ∧
    ∃R S:(↥Y₀)→ L[X], ∃c:Tier W (cost D) (a.map μ) (A.map μ),
      Sheet W c.G c.J c.d c.e (a.map μ) (A.map μ) R S ∧
      (∀i,(S i).natDegree≤(p.r u.z).natDegree-cc+v.t.natDegree) ∧
      (∀i,let y:=ψ (R i)/ψ (S i)
          V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
          V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y) ∧
      ∀i,hasHits D v.t hh (R i) (S i):=by
   intro D W
   change Recovered d D.f1 D.f0 A a 1300 V at recov
   obtain ⟨T,ts,n,tracked⟩:=recov.clean
   obtain ⟨Y₀,ys,cy,ys'⟩:=labels inj (ts.trans sv)
   choose R S cop sn eq cap max hit using fun i:↥Y₀=>u.one44 marks pr sub (ys i.property)
   let r:=fun i:↥Y₀=>μ (R i)
   let s:=fun i:↥Y₀=>μ (S i)
   let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
   have up (i:↥Y₀):
        y i=liftRat K L (u.tag47 i) ∧
        V(y i) (a.map μ)≠0 ∧
        V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
        V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
     promote N NL (sn i) (eq i) (u.tagD51 N x (sub (ys i.property)))
        (tracked _ (ys' i i.property))
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
   obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
        (show 1048575≤ W from Nat.le_add_right _ _) tu
   have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
   refine ⟨Y₀,by omega,r,s,c,?_,fun i=>(eqs i).trans_le (max i),fun i=>(up i).2.2,hit⟩
   refine c.assemble recov.jet.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
      (fun i=>(cop i).map μ) ?_ (fun i=>(up i).2.1) ?_
   · intro i
     rw [eqs]
     exact (natDegree_map_le (f:=ι)).trans (cap i)
   intro i j e
   change y i=y j at e
   rw [(up i).1,(up j).1] at e
   exact Subtype.ext (inj (ys i.property) (ys j.property) ((liftRat K L).injective e))
#print axioms sheet44
end
end LinearJet.Pencil.Reduced.Equiv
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
def rate (D:KerD45Data) (i:I):ℕ:=if D.k i=0 then 0 else if D.k i=1 then 4 else 10
def cell (D:KerD45Data):L→ℕ:=Function.extend point (rate D) (fun _=>0)
def target (D:KerD45Data):L→ L:=Function.extend point (fun i=>ι (D.y i)) (fun _=>0)

def quota (D:KerD45Data) (T:K[X]) (hh:ℕ):ℝ:=
  10*(1478821-(D.n0:ℝ)-Tloss47 D T-D.n1)+4*D.n1+6*hh

def outlay (D:KerD45Data):ℝ:=
  100*(2097152-(D.n0:ℝ)-D.n1)+16*D.n1
theorem cell_eq (D:KerD45Data) (i:I):cell D (point i)=rate D i:=point_inj.extend_apply _ _ _
theorem target_eq (D:KerD45Data) (i:I):target D (point i)=ι (D.y i):=point_inj.extend_apply _ _ _

theorem off_cell (D:KerD45Data) {x:L} (no:¬∃i,point i=x):cell D x=0:=
   Function.extend_apply' _ _ _ no

theorem grid_rank (D:KerD45Data)
    (rank:∀i,RankGrid (point i) (ι (D.y i)) (rate D i) (D.f1.map μ)):
    ∀x,RankGrid x (target D x) (cell D x) (D.f1.map μ):=by
   intro x
   by_cases r:∃i,point i=x
   · obtain ⟨i,rfl⟩:=r;rw [target_eq,cell_eq];exact rank i
   exact Or.inl (off_cell D r)
def rateOf (k:ℕ):ℕ:=if k=0 then 0 else if k=1 then 4 else 10
theorem squares_gen {ι':Type} [Fintype ι'] (k:ι'→ℕ)
    (n:Fintype.card ι'=2097152):
    let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
    let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
    ∑i:ι',(rateOf (k i):ℝ)^2=100*(2097152-a-b)+16*b:=by
   intro a b
   have e (i:ι'):(rateOf (k i):ℝ)^2=(100:ℝ)-(if k i=0 then (100:ℝ) else 0)-
          (if k i=1 then (84:ℝ) else 0):=by
      unfold rateOf
      by_cases a:k i=0
      · norm_num [a]
      by_cases b:k i=1
      · norm_num [b]
      norm_num [a,b]
   simp_rw [e]
   rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
   simp only [Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
   change (↑(2097152:ℕ):ℝ)*100-a*100-b*84=_
   rw [show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
   ring
theorem squares (D:KerD45Data): ∑i:I,(rate D i:ℝ)^2=outlay D:=by
   unfold outlay n0 n1
   exact squares_gen D.k BinaryIRSProfile.card_index
#print axioms squares
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
