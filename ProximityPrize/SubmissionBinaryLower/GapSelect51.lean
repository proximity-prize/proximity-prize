import ProximityPrize.SubmissionBinaryLower.GapHits51
import ProximityPrize.SubmissionBinaryLower.FourthNatPrune48
import ProximityPrize.SubmissionBinaryLower.FourthColorBill48
import ProximityPrize.SubmissionBinaryLower.FourthNatBridge48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCollisionMove47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Motion48
open Polynomial Family47 ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
variable {S:Finset K} {q:ℕ} {f:Family47 S q} {w:f.Rich}
  {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced} (u:v.Equiv w)

theorem partialInj51 (hq:q=1∨q=2) {W:Finset K} (sub:W⊆u.V)
    (part:∀y∈W,(gap u y).natDegree<(p.r u.z).natDegree):Set.InjOn u.tag47 W:=by
  intro y hy z hz eq
  by_contra ne
  obtain ⟨A,e⟩:=u.shift_exists47 hq (sub hy) (sub hz) eq ne u.z
  have d:p.r y∣u.numer y:=⟨v.t*A,by rw [←mul_assoc];exact e⟩
  have g:p.r y∣gap u y:=EuclideanDomain.dvd_gcd dvd_rfl d
  have gn:gap u y≠0:=ne_zero_of_dvd_ne_zero (u.good y (sub hy)).rn
      (EuclideanDomain.gcd_dvd_left _ _)
  exact (part y hy).not_ge ((u.same y (sub hy)).le.trans (natDegree_le_of_dvd g gn))

theorem reducedBound51 {y:K} (hy:y∈u.V) {A B c:K[X]}
    (pa:u.numer y=c*A) (qb:u.denom y=c*B) (cp:IsCoprime A B):
    B.natDegree+(gap u y).natDegree≤(p.r u.z).natDegree+v.t.natDegree:=by
  have qb':gap u y∣c*B:=by rw [←qb];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) v.t
  have pa':gap u y∣c*A:=by rw [←pa];exact EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨a,b,h⟩:=cp
  have gc:gap u y∣c:=by
    rw [←mul_one c,←h,mul_add,mul_left_comm c a,mul_left_comm c b]
    exact dvd_add (dvd_mul_of_dvd_right pa' _) (dvd_mul_of_dvd_right qb' _)
  have n:c*B≠0:=qb ▸ u.dn hy
  have t:=u.height47 hy
  rw [qb,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at t
  have:=natDegree_le_of_dvd gc (left_ne_zero_of_mul n)
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Motion48

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Motion48
open Polynomial B6407Table4Common B6407Prefix B6407Prefix.Sphere47 Family47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401QuotInterp B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

def boostShade51 (D:KerD45Data) (r t U:K[X]) (i loss c hits:ℕ):Prop:=
  Graph47.Ledger.shade51 D r t U i loss c 516 true hits

theorem ordinary51 {D:KerD45Data} {r t U:K[X]} {i loss c hits:ℕ}
    (b:Graph47.Ledger.shade49 D r t U i loss c 516):
    Graph47.Ledger.shade51 D r t U i loss c 516 false hits:=by
  simpa only [Graph47.Ledger.shade51,Graph47.Ledger.shade49,Bool.false_eq_true,ite_false,add_zero] using b

def boostBill51 (u:v.Equiv w) (x:Pin f w g P Az) (U:K[X]) (i:ℕ) (y:K):Prop:=
  let D:=(x.d u.z u.hz.mem).D
  boostShade51 D (p.r u.z) v.t U i (320+mass g Az y+Tloss47 D v.t)
    (gap u y).natDegree (oneFits51 D (u.numer y) (u.denom y) v.t).card

theorem buckets51 {α:Type} [DecidableEq α] (W:Finset α) (c h l:α→ℕ)
    (cap:∀y∈W,c y≤2000 ∧ h y≤16785)
    (pay:∀V⊆W,90000010000<V.card → ∀y∈V,
      (∀z∈V,l z≤l y) → (∀z∈V,c y-20≤c z) → (∀z∈V,h y-50≤h z) → False):
    W.card≤4000000000000000:=by
  let key:=fun y=>c y/20+101*(h y/50)
  let F:=fun i=>W.filter fun y=>key y=i
  obtain ⟨N,hN⟩:(∃N:ℕ,N=40000):=⟨40000,rfl⟩
  have inc:W⊆(Finset.range N).biUnion F:=by
    intro y hy
    have:=cap y hy
    exact Finset.mem_biUnion.mpr ⟨key y,Finset.mem_range.mpr (by unfold key;omega),Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
  have small (i:ℕ):(F i).card≤90000010000:=by
    by_contra! big
    obtain ⟨y,hy,lm⟩:=Finset.exists_max_image (F i) l (Finset.card_pos.mp (by omega))
    apply pay (F i) (Finset.filter_subset _ _) big y hy lm
    all_goals
      intro z hz
      obtain ⟨a,b⟩:=Finset.mem_filter.mp hy
      obtain ⟨d,e⟩:=Finset.mem_filter.mp hz
      have:=cap y a
      have p:=cap z d
      unfold key at b e
      have : h y/50=h z/50:=by
        rcases lt_trichotomy (h y/50) (h z/50) with q|q|q <;> omega
      omega
  have sum:=Finset.sum_le_sum (s:=Finset.range N) fun i _=>small i
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at sum
  have h:= (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans sum)
  rw [hN] at h
  exact h.trans (by decide)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Motion48
