import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushSignal51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushRank51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushVal51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertMiddle51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledClear51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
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

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

section
theorem quota_gen {J':Type} [Fintype J'] [DecidableEq J'] (k:J'→ℕ) (u:J'→ Prop) [DecidablePred u]
   (v:J'→ℕ) (eq:∀i,v i=if u i then rateOf (k i) else 0)
   (z:ℕ)
   (h:1478741≤(Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0)).card+
      (Finset.univ.filter (fun i=>k i=0)).card+z):
   let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
   let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
   10*(1478741-a-z-b)+4*b≤∑i,(v i:ℝ):=by
   intro a b
   rw [show (Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0))=
          Finset.univ.filter (fun j=>u j ∧ k j≠0) by ext j;simp] at h
   have q (j:J'):
      (if u j ∧ k j≠0 then (10:ℝ) else 0)≤(v j:ℝ)+(if k j=1 then (6:ℝ) else 0):=by
      rw [eq,rateOf]
      by_cases hk:k j=0
      · simp [hk]
      by_cases hu:u j <;> by_cases hl:k j=1 <;> norm_num [hk,hu,hl]
   have d:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>q j
   rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at d
   simp only [Finset.sum_const,nsmul_eq_mul] at d
   have l:(1478741:ℝ)≤((Finset.univ.filter (fun j=>u j ∧ k j≠0)).card:ℝ)+a+z:=by
      unfold a;exact_mod_cast h
   change _≤(∑i,(v i:ℝ))+b*6 at d
   linarith only [d,l]
theorem one_quota (i:ι') (h:hasHits D T (R i) (S' i)):
    quota D T≤∑j:I,(wage R S' (target D) (cell D) (some (point j)) i:ℝ):=by
   unfold quota n0 n1
   unfold hasHits countSet n0 at h
   refine quota_gen D.k (fun j=>(R i).eval (point j)=ι (D.y j)*(S' i).eval (point j))
     (fun j=>wage R S' (target D) (cell D) (some (point j)) i) ?_ (Tloss47 D T) h
   intro j
   rw [wage,target_eq,cell_eq]
   rfl

def spots:Finset L:=Finset.univ.image point

theorem on_grid {W:Finset L} (inc:spots⊆W) (a:Option L→ℝ)
    (an:a none=0) (off:∀x,(¬∃i,point i=x)→ a (some x)=0):
    ∑x∈places W,a x=∑i,a (some (point i)):=by
   rw [places,Finset.sum_insert (by simp),an,zero_add,Finset.sum_image (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn]
   have e:∑x∈spots,a (some x)=∑x∈W,a (some x):=by
      apply Finset.sum_subset inc
      intro x _ no
      apply off
      rintro ⟨i,rfl⟩
      exact no (Finset.mem_image_of_mem _ (Finset.mem_univ _))
   rw [←e,spots,Finset.sum_image point_inj.injOn]

theorem sum_fee {W:Finset L} (inc:spots⊆W) (D:KerD45Data):
    ∑x∈places W,wageCost (cell D) x=outlay D:=by
   rw [on_grid inc _ rfl (fun x n=>by rw [wageCost,off_cell D n];norm_num)]
   simp_rw [wageCost,cell_eq]
   exact squares D
theorem sum_quota [Fintype ι'] {W:Finset L} (inc:spots⊆W)
    (hits:∀i,hasHits D T (R i) (S' i)):
    (Fintype.card ι':ℝ)*quota D T≤ massK W (wage R S' (target D) (cell D)):=by
   rw [massK,Finset.sum_comm]
   have b (i:ι'):quota D T≤∑x∈places W,(wage R S' (target D) (cell D) x i:ℝ):=by
     rw [on_grid inc _ (by rw [wage,Nat.cast_zero]) (fun x n=>by simp [wage,off_cell D n])]
     exact one_quota i (hits i)
   have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
   exact m
#print axioms sum_quota
#print axioms sum_fee
end
section
def badge (D:KerD45Data) (i:I):ℕ:=if 2≤ D.k i then 1 else 0
def marks (D:KerD45Data):L→ℕ:=Function.extend point (badge D) (fun _=>0)
def badgeLow (D:KerD45Data) (T:K[X]) (i:I):ℕ:=
  if 2≤D.k i ∨ D.k i=1 ∧ T.eval (BinaryIRSProfile.domain i)≠0 then 1 else 0
def marksLow (D:KerD45Data) (T:K[X]):L→ℕ:=
  Function.extend point (badgeLow D T) (fun _=>0)
theorem marksLow_eq (D:KerD45Data) (T:K[X]) (i:I):
    marksLow D T (point i)=badgeLow D T i:=point_inj.extend_apply _ _ _
theorem off_marksLow (D:KerD45Data) (T:K[X]) {x:L} (no:¬∃i,point i=x):
    marksLow D T x=0:=Function.extend_apply' _ _ _ no
def need (D:KerD45Data) (T:K[X]):ℝ:=1478741-(D.n0:ℝ)-2*Tloss47 D T
theorem marks_eq (D:KerD45Data) (i:I):marks D (point i)=badge D i:=point_inj.extend_apply _ _ _
theorem off_marks (D:KerD45Data) {x:L} (no:¬∃i,point i=x):marks D x=0:=
   Function.extend_apply' _ _ _ no
theorem need_gen {J':Type} [Fintype J'] [DecidableEq J'] (k:J'→ℕ) (w:J'→K) (u:J'→ Prop) [DecidablePred u]
   (v:J'→ℕ) (eq:∀i,v i=if u i then (if 2≤k i ∨ k i=1 ∧ w i≠0 then 1 else 0) else 0)
   (z:ℕ) (ze:z=(Finset.univ.filter fun i=>k i=1 ∧ w i=0).card)
   (h:1478741≤(Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0)).card+(Finset.univ.filter (fun i=>k i=0)).card+z):
   let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
   let b:ℝ:=(Finset.univ.filter (fun i=>k i=1 ∧ w i=0)).card
   1478741-a-2*z≤∑i,(v i:ℝ):=by
   intro a b
   rw [show (Finset.univ.filter u \ (Finset.univ.filter fun i=>k i=0))=
          Finset.univ.filter (fun j=>u j ∧ k j≠0) by ext j;simp] at h
   have q (j:J'):
      (if u j ∧ k j≠0 then (1:ℝ) else 0)≤(v j:ℝ)+
         (if k j=1 ∧ w j=0 then (1:ℝ) else 0):=by
      rw [eq]
      by_cases hu:u j
      case neg=>simp [hu];split<;>norm_num
      by_cases hw:w j=0 <;> simp only [hu,true_and,if_true,hw,ne_eq,not_true_eq_false,and_false,or_false,
        not_false_eq_true,and_true] <;> split_ifs <;> norm_num <;> omega
   have d:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>q j
   rw [Finset.sum_add_distrib,←Finset.sum_filter,
       ←Finset.sum_filter] at d
   simp only [Finset.sum_const,nsmul_eq_mul] at d
   have l:(1478741:ℝ)≤((Finset.univ.filter (fun j=>u j ∧ k j≠0)).card:ℝ)+a+z:=by
      unfold a;exact_mod_cast h
   change _≤(∑i,(v i:ℝ))+b*1 at d
   have zb : (z:ℝ)=b:=by unfold b;exact_mod_cast ze
   linarith only [d,l,zb]
theorem one_need (i:ι') (h:hasHits D T (R i) (S' i)):
    need D T≤∑j:I,(wage R S' (target D) (marksLow D T) (some (point j)) i:ℝ):=by
   unfold need n0
   unfold hasHits countSet n0 at h
   refine need_gen D.k (fun j=>T.eval (BinaryIRSProfile.domain j)) (fun j=>(R i).eval (point j)=ι (D.y j)*(S' i).eval (point j))
     (fun j=>wage R S' (target D) (marksLow D T) (some (point j)) i) ?_ (Tloss47 D T) rfl h
   intro j
   rw [wage,target_eq,marksLow_eq]
   rfl

theorem sum_need [Fintype ι'] {W:Finset L} (inc:spots⊆W)
    (hits:∀i,hasHits D T (R i) (S' i)):
    (Fintype.card ι':ℝ)*need D T≤ massK W (wage R S' (target D) (marksLow D T)):=by
   rw [massK,Finset.sum_comm]
   have b (i:ι'):need D T≤∑x∈places W,(wage R S' (target D) (marksLow D T) x i:ℝ):=by
     rw [on_grid inc _ (by rw [wage,Nat.cast_zero]) (fun x n=>by simp [wage,off_marksLow D T n])]
     exact one_need i (hits i)
   have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
   exact m
#print axioms sum_need

end
section

def token (D:KerD45Data):Option L→ℕ
  | none=>0
  | some x=>marks D x

theorem token_le (D:KerD45Data) (x:Option L):token D x≤1:=by
   cases x with
   | none=>exact Nat.zero_le _
   | some x=>
      rw [token]
      by_cases c:∃i,point i=x
      · obtain ⟨i,rfl⟩:=c
        rw [marks_eq,badge]
        split<;> omega
      rw [off_marks D c];omega

theorem wage_le (D:KerD45Data) (R S':ι'→ L[X]) (x:Option L) (i:ι'):
    wage R S' (target D) (marks D) x i≤ token D x:=by
   cases x with
   | none=>exact le_rfl
   | some x=>rw [wage,token];split<;> omega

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

theorem vertOne44 {U:Finset K} {M:K[X]}
    (pr:Projective47 D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (400+D.n0+Tloss47 D v.t))
    (strong:∀y∈U,1478741≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
           (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (sub:U⊆u.V) {y:K} (hy:y∈U) {a:BiPoly K} (clean:IsCoprime (p.r y) (D.gj 2*a.coeff 0)):
    ∃A B:K[X],IsCoprime A B∧B≠0∧φ A=φ B*u.tag47 y ∧
       A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree ∧
       B.natDegree≤(p.r u.z).natDegree+v.t.natDegree ∧
       hasHits D v.t (A.map ι) (B.map ι) ∧
       SplitT (D.f1.map μ) (a.map μ) (μ v.t) (μ B):=by
   obtain ⟨A,B,c,pa,qb,cp⟩:=Sphere47.factor47 (u.numer y) (u.denom y) (u.dn (sub hy))
   have n:=u.dn (sub hy)
   rw [qb] at n
   have r:=pr.base y hy
   have k:IsCoprime (p.r u.z) c:=
      (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
   obtain ⟨eq,bn,ad⟩:=u.cancel_eq44 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
   refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (strong y hy),?_⟩
   · have b:=u.height47 (sub hy)
     rw [qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
     omega
   have div:B∣p.r y*v.t:=⟨c,qb.trans (mul_comm _ _)⟩
   refine ⟨μ (p.r y),by rw [←map_mul];exact map_dvd μ div,
     (Polynomial.map_ne_zero_iff (ι).injective).mpr r.1,r.2.2.2.2.1.map μ,?_⟩
   rw [coeff_map,coeff_map,←map_mul]
   rw [show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2]
   exact clean.map μ
#print axioms vertOne44
end
section
include N NL in
theorem vertSheet44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (400+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (strong:let D:=(x.d u.z u.hz.mem).D
            ∀y∈U,1478741≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
                (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000) (tu:cost (x.d u.z u.hz.mem).D≤308000)
    (ct:ChartNative47 (x.d u.z u.hz.mem).D):
    let D:=(x.d u.z u.hz.mem).D
    let W:=1048575+Roof47.excess v u.z
    ∃Y₀:Finset K,2000000≤ Y₀.card ∧
    ∃R S:(↥Y₀)→ L[X], ∃c:Vert W (cost D) (a.map μ) (A.map μ),
      Sheet W c.G c.J 0 c.e (a.map μ) (A.map μ) R S ∧
      (∀i,(S i).natDegree≤(p.r u.z).natDegree+v.t.natDegree) ∧
      (∀i,let y:=ψ (R i)/ψ (S i)
          V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
          V(y) (A.map μ)=(V(y) (a.map μ))^2*(V(y) (D.f1.map μ))^3*dL.d2 y) ∧
      (∀i,hasHits D v.t (R i) (S i)) ∧
      (∀i,SplitT (D.f1.map μ) (a.map μ) (μ v.t) (S i)) ∧
      (∀i,Push.form (D.f1.map μ) 4 (R i) (S i)≠0):=by
   intro D W
   change Recovered d D.f1 D.f0 A a 1300 V at recov
   obtain ⟨T,ts,n,tracked⟩:=recov.clean
   obtain ⟨Y₁,ys₁,cy,ys'₁⟩:=labels inj (ts.trans sv)
   have n₀:a.coeff 0≠0:=by
     simpa only [ad] using (show a.coeff a.natDegree≠0 from leadingCoeff_ne_zero.mpr recov.jet.gn)
   obtain ⟨Y₀,csub,ns,clean⟩:=p.clean hq Y₁ (D.gj 2*a.coeff 0) (mul_ne_zero D.g2_ne_zero n₀)
   have ys:=csub.trans ys₁
   have mys:Y₀.card≥2000000:=by
     have b:=(degABC D).1
     have t:=natDegree_mul_le (p:=D.gj 2) (q:=a.coeff 0)
     change cost D≤308000 at tu
     omega
   choose R S cop sn eq cap max hit splitT using fun i:↥Y₀=>u.vertOne44 pr strong sub (ys i.property)
       (clean i i.property)
   let r:=fun i:↥Y₀=>μ (R i)
   let s:=fun i:↥Y₀=>μ (S i)
   let y:=fun i:↥Y₀=>ψ (r i)/ψ (s i)
   have up (i:↥Y₀):
        y i=liftRat K L (u.tag47 i) ∧
        V(y i) (a.map μ)≠0 ∧
        V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
        V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
     promote N NL (sn i) (eq i) (u.tagD51 N x (sub (ys i.property)))
        (tracked _ (ys'₁ i (csub i.property)))
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
   obtain ⟨c⟩:=vert_of gn ((natDegree_map_eq_of_injective mi a).trans ad) (natDegree_map_le.trans bd)
        (show 1048575≤ W from Nat.le_add_right _ _) tu
   have eqs (i:↥Y₀):(s i).natDegree=(S i).natDegree:=natDegree_map_eq_of_injective (ι).injective _
   have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (r i) (s i)≠0:=by
      have hd:(D.f1.map μ).natDegree=4:=ct.hc
      apply form_nz ((_root_.map_ne_zero_iff μ mi).mpr (sn i)) hd.le
      change V(y i) (D.f1.map μ)≠0
      rw [(up i).1,←liftRat_eval]
      exact (_root_.map_ne_zero _).mpr (u.tagH51 x (sub (ys i.property)))
   refine ⟨Y₀,mys,r,s,c,?_,fun i=>(eqs i).trans_le (max i),fun i=>(up i).2.2,hit,splitT,fn⟩
   refine c.assemble recov.jet.gn recov.rel (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (sn i))
      (fun i=>(cop i).map μ) ?_ (fun i=>(up i).2.1) ?_
   · intro i
     rw [eqs]
     exact (natDegree_map_le (f:=ι)).trans (cap i)
   intro i j e
   change y i=y j at e
   rw [(up i).1,(up j).1] at e
   exact Subtype.ext (inj (ys i.property) (ys j.property) ((liftRat K L).injective e))
#print axioms vertSheet44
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
variable {s:KerD45Syzygy D}
theorem det44 (t:Twin s):t.p^2+t.q*t.r≠0:=by
   rw [t.ck]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
      (pow_ne_zero _ (loc_nonzero _))) t.cn

theorem hbez44 (t:Twin s):
    ∃v:K[X],v≠0 ∧ ∃m l:BiPoly K,C v=D.f1*m+dXBi D.f1*l:=by
   rw [nativeQuartic51]
   exact quartic_bez _ _ _ _ _ _ t.p2 t.q2 t.r2 (det44 t)

theorem hmid44 (t:Twin s):∃b:K[X],b≠0∧hasseDeriv 2 D.f1=C b:=by
   refine ⟨D.gj 1,?_,by rw [nativeQuartic51,quartic_mid]⟩
   intro z
   apply pow_ne_zero 2 t.qn
   rw [t.q2,z,mul_zero,derivative_zero]
theorem hres44 (t:Twin s) (ct:ChartNative47 D)
    {V:Finset RatK} {A a:BiPoly K} {e:ℕ}
    (j:Recovered d D.f1 D.f0 A a 1300 V) (bd:A.natDegree≤ e):
    resultant (D.f1.map μ) (A.map μ) 4 e≠0:=by
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   have fd:(D.f0.map μ).natDegree≤5:=ct.fc
   have rn:resultant (D.f0.map μ) (D.f1.map μ) 5 4≠0:=ct.rn
   rw [natDegree_map_eq_of_injective mi] at hd fd
   rw [resultant_map_map,_root_.map_ne_zero_iff μ mi] at rn ⊢
   exact jet_res j.jet j.rel (hbez44 t) (hmid44 t) hd fd rn bd
#print axioms hres44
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

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

structure Survey (D:KerD45Data) (T:K[X]) (ix b:ℕ) (dL:Hasse (FractionRing L[X]))
   (a A:BiPoly L) where
   labels:Finset K
   n:2000000≤ labels.card
   P:(↥labels)→ L[X]
   Q:(↥labels)→ L[X]
   tier:Vert (1048575+ix) (cost D) a A
   frame:Push.Frame (1048575+ix) tier.G (4*(1048575+ix)+cost D) tier.J tier.e
      a (D.f1.map μ) A P Q
   qd:∀i,(Q i).natDegree≤ b+T.natDegree
   eq:∀i,let y:=ψ (P i)/ψ (Q i)
         V(y) (D.f0.map μ)=V(y) (D.f1.map μ)*dL.d1 y ∧
         V(y) A=(V(y) a)^2*(V(y) (D.f1.map μ))^3*dL.d2 y
   hits:∀i,hasHits D T (P i) (Q i)
   clean:∀i,SplitT (D.f1.map μ) a (μ T) (Q i)
   tn:T≠0
   ct:ChartNative47 D
   cap:∀i,D.k i≤3

end Field44
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Field44
include N NL in
theorem survey44 (x:Pin f w g P Az)
    (U:Finset K) (sub:U⊆u.V) (inj:Set.InjOn u.tag47 ↑U) (M:K[X])
    (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
         (Roof47.excess v u.z) (400+(x.d u.z u.hz.mem).D.n0+Tloss47 (x.d u.z u.hz.mem).D v.t))
    (strong:let D:=(x.d u.z u.hz.mem).D
            ∀y∈U,1478741≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
                (Finset.univ.filter fun i=>D.k i=0)).card+D.n0+Tloss47 D v.t)
    (V:Finset RatK) (sv:V⊆U.image u.tag47) (many:3500000≤ V.card)
    (A a:BiPoly K)
    (recov:let D:=(x.d u.z u.hz.mem).D
           Recovered d D.f1 D.f0 A a 1300 V)
    (hq:q=1∨q=2) (ad:a.natDegree=0) (bd:A.natDegree≤15) (sz:(a.coeff 0).natDegree≤1000000) (tu:cost (x.d u.z u.hz.mem).D≤308000)
    (ct:ChartNative47 (x.d u.z u.hz.mem).D) (cap:∀i,(x.d u.z u.hz.mem).D.k i≤3)
    {s:KerD45Syzygy (x.d u.z u.hz.mem).D} (t:Twin s):
    Nonempty (Survey (x.d u.z u.hz.mem).D v.t (Roof47.excess v u.z) (p.r u.z).natDegree
      dL (a.map μ) (A.map μ)):=by
   obtain ⟨Y₀,n,R,S,c,sh,qd,eq,hits,clean,fn⟩:=
       u.vertSheet44 N NL x U sub inj M pr strong V sv many A a recov hq ad bd sz tu ct
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   have e:A.natDegree≤ c.e:=by
      rw [←natDegree_map_eq_of_injective mi]
      exact c.bd
   have rn:=hres44 t ct recov e
   have hc:=(capNative51 ct (Roof47.excess v u.z)).2.2.1
   exact ⟨⟨Y₀,n,R,S,c,⟨sh,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,qd,eq,hits,clean,v.tn,ct,cap⟩⟩
#print axioms survey44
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

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
section
def W:Finset L:=spots ∪ (μ T).roots.toFinset ∪ (a.coeff 0).roots.toFinset ∪
    Finset.univ.biUnion (fun i=>(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset)
theorem inc:spots⊆t.W:=by intro x h;simp [W,h]
theorem ig:(a.coeff 0).roots.toFinset⊆t.W:=by intro x h;simp only [W,Finset.mem_union];tauto
theorem ih (i:↥t.labels):(Push.form h₀ 4 (t.P i) (t.Q i)).roots.toFinset⊆t.W:=by
   intro x h
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)

include NL in
theorem raw (x:Option L) (i:↥t.labels):
    X^(3*valueG W₀ H₀ 4 h₀ t.P t.Q x i+2*varG W₀ t.tier.G a x) ∣
    X^(2*tord (μ T) x)*Push.form (chart W₀ t.tier.J A x) t.tier.e
     (up W₀ t.P t.Q x i) (dn t.Q x i):=by
   have c:μ T≠0:=by exact (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr t.tn
   have r:=t.frame.sheet.rawVertical NL t.frame.hd.le (fun i=>(t.eq i).2) (μ T) c t.clean
      t.tier.low t.frame.hc t.tier.ge t.frame.fn x i
   rw [t.frame.var_eq] at r
   exact r
end
section
theorem badge_gen {ι':Type} [Fintype ι'] (k:ι'→ℕ)
    (n:Fintype.card ι'=2097152):
    let a:ℝ:=(Finset.univ.filter (fun i=>k i=0)).card
    let b:ℝ:=(Finset.univ.filter (fun i=>k i=1)).card
    ∑i:ι',(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=2097152-a-b:=by
   intro a b
   have e (i:ι'):(↑(if 2≤ k i then (1:ℕ) else 0):ℝ)=(1:ℝ)-(if k i=0 then (1:ℝ) else 0)-
          (if k i=1 then (1:ℝ) else 0):=by
      split_ifs<;> norm_num<;> omega
   simp_rw [e]
   rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
   simp only [Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
   change (↑(2097152:ℕ):ℝ)*1-a*1-b*1=_
   rw [show (↑(2097152:ℕ):ℝ)=2097152 by norm_num]
   ring

theorem totalToken:(∑x∈places t.W,(token D x:ℝ))=2097152-(D.n0:ℝ)-D.n1:=by
   rw [on_grid t.inc _ (by rw [token,Nat.cast_zero]) (fun x n=>by simp [token,off_marks D n])]
   simp_rw [token,marks_eq]
   unfold n0 n1
   exact badge_gen D.k BinaryIRSProfile.card_index

theorem totalG:(∑x∈places t.W,(varG W₀ t.tier.G a x:ℝ))=(t.tier.G:ℝ):=
   t.frame.totalG t.W t.ig

theorem totalA:(∑x∈places t.W,∑i,(valueG W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))=massV H₀ 4 t.Q:=
   t.frame.hSheet.totalV t.W t.ih
theorem totalRes:(∑x∈places t.W,(varRes W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)) ≤
    (t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ):=
   t.frame.totalRes t.W

theorem totalP:(Fintype.card (↥t.labels):ℝ)*need D T≤
     massK t.W (wage t.P t.Q (target D) (marksLow D T)):=sum_need t.inc t.hits

theorem totalQ:(∑i,((t.Q i).natDegree:ℝ))≤
     (Fintype.card (↥t.labels):ℝ)*((b:ℝ)+T.natDegree):=by
   have e:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>t.qd i
   rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
   exact_mod_cast e

end
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6407Prefix B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

include N in
theorem slope_zero (hd:h.natDegree≤4) (fd:f.natDegree≤5)
   (x:L) (qn:Q.eval x≠0) (hy:h.map (evalRingHom x)=0)
   (eq:V(φ P/φ Q) f=V(φ P/φ Q) h*d.d1 (φ P/φ Q)):
   (f.map (evalRingHom x)).eval (P.eval x/Q.eval x)=0:=by
   have hn:Q≠0:=by intro z;rw [z,eval_zero] at qn;contradiction
   have fqn:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
   have ye:φ Q*(φ P/φ Q)=φ P:=mul_div_cancel₀ _ fqn
   have r:form f 5 P Q*Q+form h 4 P Q*hasseDeriv 1 Q*P=
      form h 4 P Q*Q*hasseDeriv 1 P:=by
      apply IsFractionRing.injective L[X] E
      have der:=congrArg d.d1 ye
      rw [d.m1,N.map1,N.map1] at der
      simp only [map_add,map_mul,frmRat h 4 hd hn ye,frmRat f 5 fd hn ye,eq]
      linear_combination (φ Q^5*V(φ P/φ Q) h)*der - (φ Q^4*V(φ P/φ Q) h*φ (hasseDeriv 1 Q))*ye
   have hn':evalRingHom x (form h 4 P Q)=0:=by
      rw [form_map,hy];simp [form]
   have d₀:=congrArg (evalRingHom x) r
   rw [map_add,map_mul,map_mul,map_mul,map_mul,map_mul,hn',zero_mul,zero_mul,zero_mul,zero_mul,add_zero] at d₀
   rw [form_map,form_eval _ _ _ _ (show evalRingHom x Q≠0 from qn)
         (natDegree_map_le.trans fd)] at d₀
   exact (mul_eq_zero.mp ((mul_eq_zero.mp d₀).resolve_right qn)).resolve_left (pow_ne_zero _ qn)

omit [CharP L 2] in
theorem slope_residue (x:L) (p:BiPoly L):
   (p.map (shifted x)).map (evalRingHom 0)=p.map (evalRingHom x):=by
   apply Polynomial.ext
   intro i
   simp only [coeff_map,coe_evalRingHom]
   exact (show (taylor x (p.coeff i)).eval 0= _ by rw [←coeff_zero_eq_eval_zero,taylor_coeff_zero])

theorem triple (x α:L) (p:BiPoly L) (a:OrdinaryOrder (shiftBi x α p) 3):
    (X-C α)^3∣p.map (evalRingHom x):=by
   have e:taylor α (p.map (evalRingHom x))=(shiftBi x α p).map (evalRingHom 0):=by
      rw [shiftBi,peelShift,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C,
         slope_residue,taylor_apply,add_comm]
   rw [←taylor_power_dvd,e]
   apply X_pow_dvd_iff.mpr
   intro i hi
   rw [coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
   exact a 0 i (by omega)
#print axioms slope_zero
#print axioms triple

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
