import ProximityPrize.SubmissionBinaryLower.FourthPoleSweep48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
    {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}

def bill (k m s d b:ℕ) (u:Prop) [Decidable u] : ℕ :=
  if k=0 then d else if u then s+2*b else resultantOrder m k s
def fitted (k m d b:ℕ) (u:Prop) [Decidable u] : ℕ :=
  if k=0 then d else if u then b else m

namespace FixedData
variable (p:FixedData F x y k U S P t H)
include p
theorem line (s d b:ℕ) (G:ContactPoly (Polynomial K))
    (fp:FixedPrize F G x y k U S P t s d b)
    (i:ι) (m:ℕ)
    (u:k i=0→ Tangent47.fibre F (x i) (y i) 1≠0)
    (ordinary:OrdGE (F.resultant G 1 s) (x i) (y i) (resultantOrder m (k i) s)) :
    OrdGE (F.resultant G 1 s) (x i) (y i) (bill (k i) m s d b (i∈U)) := by
  by_cases hk:k i=0
  · rw [bill,ite_eq_left hk]
    exact fp.1 i hk (u hk)
  rw [bill,ite_eq_right hk]
  split
  · exact fp.2.1 i (by assumption)
  · exact ordinary

set_option maxHeartbeats 1300000 in
theorem vanish (s d b W:ℕ) (bonus:K→ℕ) (G:ContactPoly (Polynomial K))
    (fp:FixedPrize F G x y k U S P t s d b) (mv:Moved x S P t bonus F G)
    (z:K) (hz:z∈S) (onF:evalContact (evalZContact F z) (P z)=0)
    (A:Finset ι) (m r:ι→ℕ)
    (agree:∀i,i∈A ↔ (P z).eval (x i)=(y i).eval z)
    (unitfit:∀i,k i=0 → i∈A → (Tangent47.fibre F (x i) (y i) 1).eval z≠0)
    (miss:∀i,k i=0 → r i=0)
    (ordinary:∀i,(X-C (x i))^(if i∈A then 2*m i else 2*r i)∣evalContact (evalZContact G z) (P z))
    (deg:(evalContact (evalZContact G z) (P z)).natDegree≤ W)
    (load:W<(∑i,if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i)+4*s*t.natDegree+bonus z) :
    evalContact (evalZContact G z) (P z)=0 := by
  obtain ⟨R,rn,rd,ct,cx,rs⟩:=mv z hz onF
  obtain ⟨V,ve,v0,v1⟩:=fp.2.2 z hz onF
  rw [ve] at rs deg ⊢
  obtain ⟨L,le⟩:=ct.pow_right.dvd_of_dvd_mul_left rs
  rw [le] at deg v0 v1 ⊢
  by_cases ln:L=0
  · simp [ln]
  rw [natDegree_mul (pow_ne_zero _ p.tm.ne_zero) (mul_ne_zero rn ln),
    natDegree_mul rn ln,natDegree_pow] at deg
  let n (i:ι) := if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i
  have div (i:ι) : (X-C (x i))^(n i)∣L := by
    refine (cx i).pow_left.dvd_of_dvd_mul_left ?_
    by_cases hk:k i=0
    · by_cases hi:i∈A
      · simp only [n,hi,ite_true,fitted,hk]
        exact v0 i hk ((agree i).mp hi) (unitfit i hk hi)
      simp [n,hi,miss i hk]
    by_cases hi:i∈U
    · have h: i∈A:=(agree i).mpr (p.force i hi z hz)
      simp only [n,h,ite_true,fitted,hk,ite_false,hi]
      exact v1 i hi
    refine IsCoprime.dvd_of_dvd_mul_left (y:=t^(4*s)) (p.free i hk hi).pow ?_
    specialize ordinary i
    rw [ve,le] at ordinary
    simpa only [n,fitted,hk,hi,ite_false] using ordinary
  change W<(∑i,n i)+_+_ at load
  exact False.elim (ln (B6407MixedRegular.zero_of_root_orders x L n div (by omega)))
end FixedData


end
end ProximityPrize.SubmissionBinaryLower.Pole48
