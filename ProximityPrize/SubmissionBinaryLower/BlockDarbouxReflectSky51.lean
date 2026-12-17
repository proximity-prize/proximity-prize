import ProximityPrize.SubmissionBinaryLower.FourthNatFrame48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirrorGauge51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirror51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectClip51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPay51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTagQuad51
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.S47
theorem direct44 (R:KerD45Data) {N T:K[X]} (x:L₀)
    (tx:zmap x T≠0) (rn:zmap x R.ResY≠0)
    (ct:liftC R N T=0):
    zmap x (liftH R N T)≠0:=by
  intro zero
  have t0:T≠0:=fun e=>tx (by rw [e,map_zero])
  have fz:zmap x (liftF R N T)=0:=by
    unfold liftC at ct
    have e:=congrArg (zmap x) ct
    rw [map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
    exact (mul_eq_zero.mp e).resolve_left tx
  rw [←fval _ t0,←eval_map_apply] at fz
  rw [←hval _ t0,←eval_map_apply] at zero
  have fd:(sc R.f0 T 5).natDegree≤5:=by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,natDegree_scaleRoots]
    exact R.f0_natDegree_le
  have hd:(sc R.f1 T 4).natDegree≤4:=by
    rw [hsc,natDegree_scaleRoots,R.f1_natDegree_eq]
  have e:=P64Resultant.fixed_resultant_eq_zero_of_common_root
    (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
  rw [resultant_map_map] at e
  have h:=scaled R T 0
  rw [taylor_zero,taylor_zero] at h
  rw [h,map_mul,map_pow] at e
  exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}

namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)

section
def strip44 (D:KerD45Data) (r t:K[X]):=
    (Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset).filter (openAt r t)

theorem conjugate44 (σ:L≃ₐ[K]L) (v:L) (p:K[X]):
    zmap (σ v) p=σ (zmap v p):=by
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>rw [map_add,map_add,map_add,hp,hq]
   | monomial n a=>
     simp only [zapply,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]
     rw [show σ (ι a)=ι a from σ.commutes _]

theorem strip_inv44 (D:KerD45Data) (r t:K[X]) (σ:L≃ₐ[K]L) (v:L)
    (hv:v∈strip44 D r t):σ v∈strip44 D r t:=by
   obtain ⟨e,hr,ht⟩:=Finset.mem_filter.mp hv
   refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
   · apply Finset.mem_union.mpr
     rcases Finset.mem_union.mp e with k|k
     · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
       exact Or.inl (Finset.mem_image.mpr ⟨i,hi,(σ.commutes _).symm⟩)
     · right
       rw [Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply] at k ⊢
       rw [conjugate44,k,map_zero]
   · rw [conjugate44]
     exact (_root_.map_ne_zero _).mpr hr
   · rw [conjugate44]
     exact (_root_.map_ne_zero _).mpr ht

theorem atGrid44 {p:K[X]} (c:IsCoprime p Ndom) (i:I):zmap (x i) p≠0:=by
   change (p.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
   rw [eval_map_apply]
   exact (_root_.map_ne_zero _).mpr (grid_unit47 c i)

include a in
theorem strip_ne44 (clean:∀j∈U,IsCoprime (S j) D.ResY)
    {v:L} (hv:v∈strip44 D r t) (j:K) (hj:j∈U):zmap v (S j*t)≠0:=by
   obtain ⟨e,_,ht⟩:=Finset.mem_filter.mp hv
   rw [map_mul]
   refine mul_ne_zero ?_ ht
   rcases Finset.mem_union.mp e with k|k
   · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
     exact atGrid44 (a.base _ hj).2.2.1 i
   · rw [Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply] at k
     exact ((zcop _ _).mp (clean j hj) v).resolve_right (not_not.mpr k)

end
section
theorem Ground.stripSub44 {M:Finset L} (d:Ground M U D P S r t u g):
    strip44 D r t⊆M:=by
   intro i hi
   exact (Finset.union_subset d.grid d.cash) (Finset.mem_filter.mp hi).1

include a
theorem strip_spend44:
    (∑v∈strip44 D r t,rootMultiplicity v (resultant47 D))+
       (20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)≤ D.ResY.natDegree:=by
   obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
   have s:=d.stripSub44
   have e:resultant47 D=D.ResY.map ι:=by
     unfold resultant47 h f
     rw [resultant_map_map]
     rfl
   rw [←d.spend,←show M.filter (·∈strip44 D r t)=strip44 D r t by
        ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
        Finset.sum_filter,←Finset.sum_add_distrib]
   apply le_trans _ (upto_ord M D.ResY)
   apply Finset.sum_le_sum
   intro v _
   split
   · next hv=>
     rw [(a.empty v (Finset.mem_filter.mp hv).2).1,add_zero,e]
     exact le_rfl
   · rw [zero_add]
     by_cases op:openAt r t v
     · rw [(a.empty v op).1];exact Nat.zero_le _
     · have h:=(a.covered v op).1
       rw [e] at h;exact h
theorem strip_debit44 {j:K} (hj:j∈U):
    (∑v∈strip44 D r t,ord v (hval D P S t j))+
       (4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=(hval D P S t j).natDegree:=by
   obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
   have s:=d.stripSub44
   rw [←d.debit,←d.hdeg j hj,←show M.filter (·∈strip44 D r t)=strip44 D r t by
        ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
        Finset.sum_filter,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split
   · next hv=>rw [(a.empty v (Finset.mem_filter.mp hv).2).2.1,add_zero]
   · next hv=>
     rw [zero_add]
     by_cases op:openAt r t v
     · rw [(a.empty v op).2.1]
       symm
       by_cases ex:zmap v (S j*t)=0
       · exact a.pole v op.2 j hj ex
       · have re:zmap v D.ResY≠0:=by
           intro e
           apply hv
           refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr ?_),op⟩
           rw [Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply]
           exact e
         exact ord_zero (Motion48.direct44 D v ex re (a.graph j hj).1)
     · exact ((a.covered v op).2 j hj).symm
#print axioms strip_debit44

end
section

open Crop51
open Darboux51.Sections51.Grove
set_option maxRecDepth 16000
/-- Low sites use the two smaller grid patches. A pole at a one-site
    removes that site from the strip altogether. -/
theorem strip_bounty44_low (s:KerD45Syzygy D) (r t:K[X]):
    (∑v∈strip44 D r t,bounty51 s v)+2286*D.n0+580*D.n1+3412*Tloss47 D t ≤
        3992*2097152+2400*D.n3+168*(off s).card:=by
   let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
   let f (v:L):=if openAt r t v then bounty51 s v else 0
   have eq:(∑v∈strip44 D r t,bounty51 s v)=∑v∈M,f v:=by
     simp only [strip44,M,f,Finset.sum_filter]
   rw [eq,split_fin M Finset.subset_union_left]
   have p0 (v:L) (hv:v∈away M):f v=0:=by
     have no:¬∃i:I,x i=v:=by
       rintro ⟨i,rfl⟩
       exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
     have bv:bounty51 s v=0:=by
       unfold bounty51
       split
       · contradiction
       · rfl
     simp only [f,bv,ite_self]
   rw [Finset.sum_eq_zero p0,add_zero]
   have p (i:I):f (x i)+2286*zero D i+580*one D i+3412*pilot D t i ≤
       3992+2400*three D i+168*flag (i∈off s):=by
     have zx:zmap (x i) t=ι (t.eval (BinaryIRSProfile.domain i)):=eval_map_apply ι _
     by_cases h:openAt r t (x i)
     · have tn:t.eval (BinaryIRSProfile.domain i)≠0:=by
         intro he
         exact h.2 (by rw [zx,he,map_zero])
       simp only [f,if_pos h,bounty_grid]
       have pl:pilot D t i=0:=by simp [pilot,flag,tn]
       rw [pl]
       unfold area51 zero one three flag
       split_ifs <;> omega
     · simp only [f,if_neg h]
       unfold zero one three pilot flag
       split_ifs <;> first | omega | grind
   have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
   simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,pilot_sum,flag_sum,
     Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
     Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
   exact c

include a in
theorem strip_hit44 {j:K} (hj:j∈U) {i:I}
    (hi:i∈fitsProjective47 D (P j) (S j*t) t):
    x i∈strip44 D r t∧hit51 D (P j) (S j*t) (x i)=true:=by
   obtain ⟨_,ht,e⟩:=Finset.mem_filter.mp hi
   refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
     (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),atGrid44 a.rc i,?_⟩,?_⟩
   · change (t.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
     rw [eval_map_apply]
     exact (_root_.map_ne_zero _).mpr ht
   · rw [hit_grid]
     exact decide_eq_true e

include a in
theorem strip_count44 {j:K} (hj:j∈U):
    1479141≤(∑v∈strip44 D r t,(if hit51 D (P j) (S j*t) v then 1 else 0))+loss:=by
   apply (a.many j hj).trans
   apply Nat.add_le_add_right
   let F:=fitsProjective47 D (P j) (S j*t) t
   have e:F.image x⊆strip44 D r t:=by
     intro z hz
     obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
     exact (a.strip_hit44 hj hi).1
   apply le_trans _ (Finset.sum_le_sum_of_subset e)
   rw [Finset.sum_image x_inj.injOn]
   refine le_of_eq ?_
   have p (i:I) (hi:i∈F):(if hit51 D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
     if_pos (a.strip_hit44 hj hi).2
   exact ((Finset.sum_congr rfl p).trans (by simp [F])).symm

end
section

open Crop51
open Darboux51.Sections51.Grove
include a in
theorem strip_time44 {j:K} (hj:j∈U) {B:ℕ}
    (work:∀v∈strip44 D r t,earns51 D (P j) (S j*t) B v):
    let V:=strip44 D r t
    let R:=∑v∈V,r51 D (P j) (S j*t) v
    let T:=∑v∈V,speed51 D (P j) (S j*t) B v
    T≤2*R∧R+2*1479141≤ T+2*(loss+D.n0+D.n1):=by
   intro V R T
   let A:=r51 D (P j) (S j*t)
   let M:=speed51 D (P j) (S j*t) B
   let F:=fitsProjective47 D (P j) (S j*t) t
   have p (v:L) (hv:v∈V):A v≤ M v∧M v≤2*A v:=by
     obtain ⟨x,y,_⟩:=work v hv
     exact ⟨by unfold A M;omega,y⟩
   constructor
   · unfold R T
     rw [Finset.mul_sum]
     exact Finset.sum_le_sum fun v hv=>(p v hv).2
   have e:((F\low D).image x)⊆V:=by
     intro z hz
     obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
     exact (a.strip_hit44 hj (Finset.mem_sdiff.mp hi).1).1
   have xh (i:I) (hi:i∈F\low D):2≤ M (x i)-A (x i):=by
     obtain ⟨hit,n⟩:=Finset.mem_sdiff.mp hi
     have k:2≤ D.k i:=by
       by_contra! h
       exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
     obtain ⟨xo,xe⟩:=a.strip_hit44 hj hit
     obtain ⟨l,_,g⟩:=work _ xo
     have:=g i rfl k xe
     unfold A M
     omega
   have gain:2*(F\low D).card≤∑v∈V,(M v-A v):=by
     apply le_trans _ (Finset.sum_le_sum_of_subset e)
     rw [Finset.sum_image x_inj.injOn]
     have h:=Finset.sum_le_sum xh
     rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
     exact h
   have total:R+(∑v∈V,(M v-A v))=T:=by
     change (∑v∈V,A v)+(∑v∈V,(M v-A v))=∑v∈V,M v
     rw [←Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun v hv=>Nat.add_sub_of_le (p v hv).1
   have co:=a.many j hj
   have l:F.card≤(F\low D).card+(low D).card:=Finset.card_le_card_sdiff_add_card
   rw [low_card] at l
   change 1479141≤ F.card+loss at co
   omega
#print axioms strip_time44

end
end
end Graph47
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

variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)

theorem total44 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (W:Finset L) (plan:Bool):
    (∑v∈W,weight51 D P Q B v plan)=
     (if plan then 21 else 20)*(∑v∈W,if hit51 D P Q v then 1 else 0)+
      (if plan then 6 else 8)*(∑v∈W,r51 D P Q v)+
        (if plan then (∑v∈W,speed51 D P Q B v) else 0):=by
   cases plan
   · simp only [weight51,Grove.earned,Bool.false_eq_true,ite_false,add_zero,Finset.mul_sum,
        ←Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro v _
     split<;> simp
   · simp only [weight51,Grove.earned,ite_true,Finset.mul_sum,←Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro v _
     split<;> simp

def Base44 (D:KerD45Data) (U:Finset K) (P S:K→ K[X]) (r t u g:K[X])
    (loss:ℕ) (F:Bool→ Patch51) (dL:Hasse EL) (y:K→ EK) (T:K→ℕ):=
   ∀j∈U,∃A R:ℕ,1479141≤ A+loss ∧
      R+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree) =
            (liftH D (P j) (S j*t)).natDegree ∧
      T j≤2*R∧R+2*1479141≤ T j+2*(loss+D.n0+D.n1) ∧
      ∀plan:Bool,(F plan).provided D.f1 D.f0 (r*t) dL (y j)
           ((if plan then 21 else 20)*A+(if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)

include a N NL in
theorem finite44 (ct:ChartNative47 D) (s:KerD45Syzygy D) (k:∀i,D.k i≤3)
    (clean:∀j∈U,IsCoprime (S j) D.ResY)
    (y:K→ EK) (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
    (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
    ∃ (F:Bool→ Patch51) (T:K→ℕ),
      145*(F false).cost+263*(F true).cost+
           408*120*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)+
           408*(2286*D.n0+580*D.n1+3412*Tloss47 D t) ≤
        408*(3992*2097152+2400*D.n3+168*(off s).card+120*D.ResY.natDegree) ∧
       Base44 D U P S r t u g loss F dL y T:=by
   let W:=Graph47.strip44 D r t
   let Q:=fun j=>S j*t
   let B:=U.sup (fun j=>(liftH D (P j) (Q j)).natDegree)
   have cap (v:L) (_:v∈W) (j:K) (hj:j∈U):r51 D (P j) (Q j) v≤ B:=by
      have p:=Graph47.upto_ord {v} (liftH D (P j) (Q j))
      rw [Finset.sum_singleton] at p
      exact p.trans (Finset.le_sup (f:=fun i=>(liftH D (P i) (Q i)).natDegree) hj)
   have ev (j:K) (hj:j∈U):φ (P j)/φ (Q j)=y j:=by
     have bn:φ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] EK)).mpr (a.qn hj)
     rw [eq j hj]
     exact mul_div_cancel_left₀ _ bn
   obtain ⟨F,cost,work,paid⟩:=fill NL N ct s k B U P Q (r*t) W
     (Graph47.strip_inv44 D r t) (fun x hv=>by
       change B6407NativePlace.Fourth47.Projective47.zmap x (r*t)≠0
       rw [map_mul]
       exact mul_ne_zero (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2)
     (fun _ hv j hj=>a.strip_ne44 clean hv j hj) a.graph cap
     (fun j hj=>by rw [ev j hj];exact dy j hj) (Scene.load NL)
   refine ⟨F,(fun j=>∑v∈W,speed51 D (P j) (Q j) B v),?_,?_⟩
   · rw [Finset.sum_add_distrib,←Finset.mul_sum] at cost
     have b:=Graph47.strip_bounty44_low s r t
     have p:=a.strip_spend44
     unfold W at cost
     omega
   intro j hj
   have b:=a.strip_time44 hj (work j hj)
   refine ⟨_,_,a.strip_count44 hj,a.strip_debit44 hj,b.1,b.2,?_⟩
   intro plan
   have p:=paid j hj plan
   rw [ev j hj,total44] at p
   exact p
#print axioms finite44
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
namespace Mirror51
variable {W T:ℕ}
theorem bot_dx44 (s:At D W T) (j:ℕ):(bot D W T j).derivative=0:=by
   unfold bot
   by_cases n:(f D).coeff (2*j)=0
   · rw [n,reflect_zero,map_zero]
   have b:=s.2.2 j n
   have e:=s.1
   apply mul_left_cancel₀ (X_ne_zero (R:=L))
   rw [mul_zero,flip _ _ 0 (by rw [mul_assoc] at b ⊢;omega) (by omega),(native D j).2.1]
   simp

theorem plane44 (ct:ChartNative47 D) (s:At D W T):
    Plane51 (curve D W T).h (curve D W T).f:=by
   constructor
   · apply Darboux51.Sections51.Mirror51.evenFlat
     intro i hi
     rw [show i=2*(i/2)+1 by omega,coeff_hz]
   · apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
     rw [coeff_dXBi,coeff_zero]
     rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
     · rw [←two_mul] at e
       rw [e,(coeff_f ct k).1,bot_dx44 s]
     · rw [e,(coeff_f ct k).2]
       ext i
       rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
       rcases (show (i+1)%2=0∨(i+1+1)%2=0 by omega) with u|u
       · rw [CharTwo.natCast_eq_mod (i+1),u,Nat.cast_zero,mul_zero]
       · rw [CharTwo.natCast_eq_mod (i+1+1),u,Nat.cast_zero,mul_zero,zero_mul]
   · apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
     rw [coeff_derivative,←Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_dXBi]
     rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
     · rw [←two_mul] at e
       rw [e,show (2*k).succ%2=1 by omega,Nat.cast_one,mul_one,(coeff_f ct k).2,coeff_h ct]
     · rw [e,show (2*k+1).succ%2=0 by omega,Nat.cast_zero,mul_zero,coeff_hz,map_zero]

#print axioms plane44
end Mirror51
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
include NL in
theorem terminal44 (v:Curve L) (pl:Plane51 v.h v.f) (prim:v.Prim) (an:v.a≠0)
    (rn:resultant v.f v.h 5 4≠0)
    (U:Finset K) (ne:U.Nonempty) (y:K→ EL) (r:K→ℕ)
    (reg:∀ j∈U,high 0 (y j))
    (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
    (hr:∀j∈U,high (r j) (V(y j) v.h))
    (he:∀j∈U,¬high (r j+1) (V(y j) v.h)):
    ∃ (R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (T:K→ℕ),
      145*(R false).cost+263*(R true).cost≤408*120*(resultant v.f v.h 5 4).rootMultiplicity 0 ∧
      ∀j∈U,r j≤ T j∧T j≤2*r j ∧
        ∀plan:Bool,paidUp (R plan) v.h v.f dL (y j)
           ((if plan then 6 else 8)*r j+(if plan then T j else 0)) (T j):=by
   let B:=U.sup r
   obtain ⟨g,ga,gp,gn,m,f,h,q⟩:=rationalChart51 NL v prim an rn U y r B reg graph hr he
      (fun j hj=>Finset.le_sup (f:=r) hj)
   let a:Scene g B v.h v.f:=⟨0,pl,root51,by simpa using f,by simpa using h⟩
   obtain ⟨i,hi⟩:=ne
   letI:Nonempty (g.Sect B):=⟨(q i hi).choose⟩
   have q':=q
   choose! s eq using q'
   obtain ⟨R,c,w⟩:=Scene.load NL a false 0 false (U.image s)
     ⟨ga,gp,gn,by intro h;contradiction⟩
   rw [m,bounty] at c
   let T (j:K):=rate51 false (s j).M (s j).r B
   refine ⟨R,T,by simpa only [Bool.false_eq_true,ite_false,zero_add,mul_assoc] using c,?_⟩
   intro j hj
   have b:=rateBounds51 false (s j) gp
   have e:=(eq j hj).1
   change 3*(s j).r≤2*T j∧T j≤2*(s j).r at b
   refine ⟨by omega,by omega,?_⟩
   intro plan
   by_cases pos:0<(s j).r
   · left
     have g0:high (8*B+100) (y j-ψ (a.point (s j))):=by
        simpa [a,Scene.point] using (eq _ hj).2
     have k:=w _ (Finset.mem_image_of_mem s hj) (y j) (graph j hj) g0 (Or.inr pos) plan
     rw [←e]
     cases plan<;> simpa [Grove.earned,fit51,T] using k
   · exact Or.inr ⟨by split_ifs<;> omega,reg j hj⟩
#print axioms terminal44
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
namespace Mirror51
open Darboux51.Sections51.Mirror51
theorem mirror44 (D:KerD45Data) (ct:ChartNative47 D) (ix:ℕ):
    let W:=1048575+ix
    ∃ (δ:ℕ) (v:Curve L),δ≤4*ix+2∧v.a≠0∧v.Prim ∧
      resultant v.f v.h 5 4≠0 ∧
      rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4≤(20*1048575+9*cost D-4)+9*δ ∧
      View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
   intro W
   have wt:5242875≤ D.W_F+1:=D.hWF_lo
   have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw [show wY=1048575 from rfl];omega
   have rr:R D=20*1048575+9*cost D-4:=by
     clear * - wt
     unfold R N47.H cost
     rw [show wY=1048575 from rfl]
     generalize D.W_F=z at wt ⊢
     norm_num
     omega
   have deg:(resultant47 D).natDegree=D.ResY.natDegree:=by
     unfold resultant47 h f
     rw [resultant_map_map,coe_mapRingHom,natDegree_map]
     rfl
   rw [←rr,←hh,←deg]
   obtain ⟨T,k,m,q⟩:=least ct ix
   obtain ⟨n,d⟩:=mirror_res ct k (by omega)
   obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
   subst T
   have pl:Plane51 (N47.h D) (N47.f D):=by
      have native:=nativePlane51 D
      constructor
      · rw [h,derivative_map,native.hy,Polynomial.map_zero]
      · rw [f,←mapDx,native.fx,Polynomial.map_zero]
      · rw [f,h,derivative_map,native.fy,mapDx]
   refine ⟨δ,_,by omega,mirror_a ct _ _,q,n,?_,
       ⟨by omega,Nat.even_iff.mpr k.1,k.caps.1,k.caps.2,mirror_h ct _ _,mirror_f ct k,pl,plane44 ct k⟩⟩
   unfold R N47.H at *
   omega
#print axioms mirror44
end Mirror51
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
local notation "σ" => liftRat K L
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)

def Top44 (D:KerD45Data) (U:Finset K) (P S:K→ K[X]) (t:K[X]) (ix δ:ℕ) (h' f':BiPoly L)
    (F:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (dL:Hasse EL) (y:K→ EK) (T:K→ℕ):=
   ∀j∈U,∃R:ℕ,
      R+(liftH D (P j) (S j*t)).natDegree=4*1048575+cost D+δ+4*(S j*t).natDegree ∧
      R≤ T j∧T j≤2*R ∧
      ∀plan:Bool,paidUp (F plan) h' f' dL (revTag (1048575+ix) (σ (y j)))
           ((if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)

include a N NL in
theorem sky44 (ct:ChartNative47 D) (ne:U.Nonempty) (y:K→ EK)
    (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
    (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
   ∃ (δ:ℕ) (h' f':BiPoly L) (F:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L) (T:K→ℕ),
      δ≤4*ix+2 ∧
      145*(F false).cost+263*(F true).cost+408*120*(D.ResY.natDegree+16*ix+4) ≤
        408*120*((20*1048575+9*cost D-4)+9*δ) ∧
      View (1048575+ix) (4*1048575+cost D+δ) (N47.h D) (N47.f D) h' f' ∧
      Top44 D U P S t ix δ h' f' F dL y T:=by
   obtain ⟨δ,v,de,an,prim,rn,res,b⟩:=Mirror51.mirror44 D ct ix
   let zeta:=fun j=>revTag (1048575+ix) (σ (y j))
   let Q:=fun j=>S j*t
   let A:=fun j=>liftH D (P j) (Q j)
   let M:=4*1048575+cost D+δ
   let H:=fun j=>M+4*(Q j).natDegree
   let s:=fun j=>H j-(A j).natDegree
   have reg (j:K) (hj:j∈U):high 0 (zeta j):=by
     have e:ψ ((P j).map ι)=ψ ((Q j).map ι)*σ (y j):=by
       simpa only [map_mul,liftRat_map,coe_mapRingHom,Q,Polynomial.map_mul] using congrArg (σ) (eq j hj)
     apply uniform44 e (Graph47.mapped (a.qn hj))
     unfold Q
     rw [natDegree_map,natDegree_map,natDegree_mul (a.base j hj).1 a.tn]
     have:=a.deg j hj
     omega
   have graph (j:K) (hj:j∈U):V(zeta j) v.f=V(zeta j) v.h*dL.d1 (zeta j):=by
     apply b.dir NL
     have e:=congrArg (σ) (dy j hj)
     rw [map_mul,liftRat_eval,liftRat_eval,(liftRat_d12 N NL _).1] at e
     exact e
   have p (j:K) (hj:j∈U):(A j).natDegree≤ H j ∧
       high (s j) (V(zeta j) v.h) ∧ ¬high (s j+1) (V(zeta j) v.h):=by
     have e:ψ ((A j).map ι)=ψ ((Q j).map ι)^4*V(σ (y j)) (N47.h D):=by
       simpa only [map_mul,map_pow,liftRat_map,liftRat_eval,coe_mapRingHom,A,Q,Polynomial.map_mul]
         using congrArg (σ) (hom51 D _ _ _ (eq j hj)).1
     have z:=exact44 e (Graph47.mapped (a.qn hj)) (Graph47.mapped (a.graph j hj).2)
       (b.hEq _) ((reg j hj).ev v.h)
     rw [natDegree_map,natDegree_map] at z
     exact z
   obtain ⟨F,T,c,pay⟩:=terminal44 NL v b.pl' prim an rn U ne zeta s reg graph
      (fun j hj=>(p j hj).2.1) (fun j hj=>(p j hj).2.2)
   refine ⟨δ,v.h,v.f,F,T,de,by omega,b,?_⟩
   intro j hj
   exact ⟨s j,Nat.sub_add_cancel (p j hj).1,pay j hj⟩
#print axioms sky44
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
