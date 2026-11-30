import ProximityPrize.SubmissionBinaryLower.ZeroP0Protocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD BCHKSSubstitutionVanish P64LineOrder
open B6407IntFarkas P64Caps.Weighted
open B6407HybridP64 (A BadOn6407 linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The geometric output of a price construction. Both ordinary and
line-order equations are paid by the checked native original-label bounds. -/
inductive SliceTicket (u₀ u₁ : I→K) (q : ℕ) (S : Finset K)
    (P : K→K[X]) (Az : K→Finset I) (budget : ℕ) : Prop
  | ordinary (Q : BiPoly (Polynomial K)) (degree height : ℕ)
      (nonzero : Q≠0) (deg : Q.natDegree≤degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤height)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (paid : max (height:ℚ) (arklibBoundPowQ q degree height)≤budget)
  | lineOrder (Q : BiPoly (Polynomial K)) (m degree height weight gap : ℕ)
      (witness : CapWitness)
      (check : Binary6407NativeCaps.allowance m degree weight gap q height budget witness=true)
      (nonzero : Q≠0) (deg : Q.natDegree≤degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤height)
      (spatial : weightedSupportDegree Q wY≤weight)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (deficit : ∀ z∈S,(weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*(m:ℤ))*((Az z).card-(A:ℤ))≤(gap:ℤ))

theorem SliceTicket.card_le {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {budget : ℕ}
    (t : SliceTicket u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤budget := by
  cases t with
  | ordinary Q d T qn qd hs van paid =>
    have qp : 1≤q := by omega
    have h := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q d T qn qd hs S P Az
      deg van many (fun z hz i hi => (agree z hz i).mp hi) bad
    exact (Nat.cast_le (α:=ℚ)).mp (h.trans paid)
  | lineOrder Q m d T W g wit chk qn qd hs qw van dg =>
    exact (Nat.cast_le (α:=ℚ)).mp
      (B6407CapSound.priced_labels u₀ u₁ m d T W g q budget wit hq chk Q qn qw qd hs
        S P Az deg van many agree bad dg)

/-- A representative may choose one equation or several equations covering
subfamilies. The prices, including the explicit exceptions, share one budget. -/
def FamilyPayment (u₀ u₁ : I→K) (q : ℕ) (S : Finset K)
    (P : K→K[X]) (Az : K→Finset I) (budget : ℕ) : Prop :=
  ∃ (E : Finset K) (n : ℕ) (parts : Fin n→Finset K) (cost : Fin n→ℕ),
    (∀ i,parts i⊆S) ∧ S⊆E∪Finset.univ.biUnion parts ∧
      (∀ i,SliceTicket u₀ u₁ q (parts i) P Az (cost i)) ∧ E.card+(∑ i,cost i)≤budget

theorem card_le_of_family_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {budget : ℕ}
    (pay : FamilyPayment u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤budget := by
  classical
  obtain ⟨E,n,parts,cost,sub,cover,tickets,total⟩ := pay
  have prices : ∀ i,(parts i).card≤cost i := fun i =>
    (tickets i).card_le hq (fun z hz => deg z (sub i hz)) (fun z hz => many z (sub i hz))
      (fun z hz => agree z (sub i hz)) (fun z hz => bad z (sub i hz))
  calc
    _≤(E∪Finset.univ.biUnion parts).card := Finset.card_le_card cover
    _≤E.card+(Finset.univ.biUnion parts).card := Finset.card_union_le _ _
    _≤E.card+(∑ i,(parts i).card) := Nat.add_le_add_left Finset.card_biUnion_le _
    _≤E.card+(∑ i,cost i) := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => prices i)) _
    _≤_ := total

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
