import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402HardFactor B6407NativeLabelAssembly
open B6407HybridP64 (A linePow eval_linePow)
open B6407GroupedTail B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def twiceCharge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(B6407LabelAlphabet.exceptions f).card + (B6407BetaMarked.finiteOnes f).card +
    6*(B6407LabelAlphabet.forced f).card

abbrev ticketPrice (q : ℕ) : ℕ := 4999000000000000000*q

private def witnessGT (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,843,10821304320,150,150,432661,10436216050,10821401070,0,0⟩ else ⟨true,843,10821304320,150,150,432661,10436216050,21642802140,0,0⟩

private theorem priced (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 8500 B6410GroupedAlphabet.dG B6410GroupedAlphabet.WG 178954771 q (B6410GroupedAlphabet.seedG q) (ticketPrice q) (witnessGT q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem native_vanish {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (rep : NativeAt f z P Az) :
    evalContact (evalZContact f.F z) P=0 := by
  have root := rep.D.hFvan
  have contact := rep.contact
  unfold B6407Table4Common.KerD45Data.F at contact
  rw [contact,rep.message] at root
  exact root

theorem payment_of_large_charge {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F<106*q) (big : 150004≤twiceCharge f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩ :=
    B6410GroupedAlphabet.select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
      (B6407LabelAlphabet.forced f) big
  have two (i : I) (hi : i∈E) : f.k i=2 := (Finset.mem_filter.mp (sE hi)).2.1
  have eex (i : I) (hi : i∈E) : exceptional f i := (Finset.mem_filter.mp (sE hi)).2.2
  have one (i : I) (hi : i∈F) : f.k i=1 ∧ exceptional f i := by
    have p := sF hi
    change i∈Finset.univ.filter (fun j => f.k j=1 ∧ exceptional f j) at p
    exact (Finset.mem_filter.mp p).2
  have three (i : I) (hi : i∈B) : f.k i=3 := (Finset.mem_filter.mp (sB hi)).2
  have bex (i : I) (hi : i∈B) : exceptional f i := order_three_exceptional f i (three i hi)
  have ef : Disjoint E F := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
  have eb : Disjoint E B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (2:ℕ)≠3) ((two i e).symm.trans (three i h))
  have fb : Disjoint F B := Finset.disjoint_left.mpr fun i e h =>
    (by decide : (1:ℕ)≠3) ((one i e).1.symm.trans (three i h))
  let tails := E∪F
  have tex (i : I) (hi : i∈tails) : exceptional f i :=
    (Finset.mem_union.mp hi).elim (eex i) (fun h => (one i h).2)
  have Hcap : mixed q f.F≤106*q := height.le
  choose tail tdegree tlead tform twitness using fun i : tails => ordinate_alternative f i.1 (tex i.1 i.2)
  let Tfun (i : I) : Polynomial K[X] := if h : i∈tails then tail ⟨i,h⟩ else 1
  have lookup (i : I) (h : i∈tails) : Tfun i=tail ⟨i,h⟩ := dite_eq_left h
  have tn (i : I) (hi : i∈tails) : Tfun i≠0 := by
    rw [lookup i hi]
    apply leadingCoeff_ne_zero.mp
    rw [tlead ⟨i,hi⟩]
    exact leading_ne f i (tex i hi)
  have tb (i : I) (hi : i∈tails) : InBox (Tfun i) (B6410GroupedAlphabet.degreeCap E i) (106*q) := by
    rw [lookup i hi]
    refine ⟨?_,tail_seed_cap f i Hcap (tex i hi) _ (tform ⟨i,hi⟩)⟩
    by_cases e : i∈E
    · simpa [B6410GroupedAlphabet.degreeCap,e,two i e] using tdegree ⟨i,hi⟩
    · have ff : i∈F := (Finset.mem_union.mp hi).resolve_left e
      simpa [B6410GroupedAlphabet.degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
  have seedRoom : q*B6410GroupedAlphabet.dG≤B6410GroupedAlphabet.seedG q :=
    Nat.mul_le_mul_left q (by decide : B6410GroupedAlphabet.dG≤477450000) |>.trans_eq (Nat.mul_comm q 477450000)
  have width (i : I) (_ : i∈tails) : B6410GroupedAlphabet.degreeCap E i*B6410GroupedAlphabet.tailDepth E i≤B6410GroupedAlphabet.dG := by
    unfold B6410GroupedAlphabet.degreeCap B6410GroupedAlphabet.tailDepth
    split_ifs <;> decide
  have heightRoom (i : I) (_ : i∈tails) : 106*q*B6410GroupedAlphabet.tailDepth E i≤B6410GroupedAlphabet.seedG q := by
    unfold B6410GroupedAlphabet.tailDepth
    rcases hq with rfl|rfl <;> split_ifs <;> decide +kernel
  have fee := B6410GroupedAlphabet.dimension BinaryLargeGap.index_card q hq E F B ef eb fb half cF charge
  obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩ :=
    B6407GroupedTail.interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (B6410GroupedAlphabet.primary E F B) tails Tfun
      (B6410GroupedAlphabet.degreeCap E) (B6410GroupedAlphabet.tailDepth E) tn tb
      (by decide : 1048575*B6410GroupedAlphabet.dG≤B6410GroupedAlphabet.WG) seedRoom width heightRoom fee
  let sites := tails∪B
  let Sbad := sites.biUnion fun i => S.filter fun z => (leading f i).eval z=0
  let good := S\Sbad
  have Sbad_count : Sbad.card≤150004*(106*q) := by
    have site (i : I) (hi : i∈sites) : exceptional f i :=
      (Finset.mem_union.mp hi).elim (tex i) (bex i)
    have bound := seed_union_bound f Hcap sites site S
    have c := (Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
    have d : sites.card≤150004 := c.trans (by rcases charge with hch | ⟨he, hh, hb⟩ <;> omega)
    exact bound.trans (Nat.mul_le_mul_right _ d)
  let data (z : K) (hz : z∈S) := Classical.choice (native z hz)
  have back {z : K} (h : z∈good) : z∈S := (Finset.mem_sdiff.mp h).1
  have safe (z : K) (h : z∈good) (i : I) (hi : i∈sites) : (leading f i).eval z≠0 := by
    intro hz
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
  have deg (z : K) (hz : z∈S) : (P z).natDegree≤wY := by
    rw [←(data z hz).message]
    exact (data z hz).D.hPdeg
  have van (z : K) (hz : z∈S) : evalContact (evalZContact f.F z) (P z)=0 := by
    exact native_vanish (data z hz)
  have agree (z : K) (hz : z∈S) (i : I) :
      i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
    let rep := data z hz
    have a := rep.fullFits i
    rw [rep.fitSet,rep.message,rep.received] at a
    rw [eval_linePow]
    exact a
  have tailLoad : 2386*75002≤(∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+7158*B.card := by
    change 2386*75002≤(∑ i∈E∪F,B6410GroupedAlphabet.tailDepth E i)+7158*B.card
    rw [Finset.sum_union ef]
    have ee : (∑ i∈E,B6410GroupedAlphabet.tailDepth E i)=2386*E.card := by
      rw [show 2386*E.card=∑ _i∈E,2386 by simp [Nat.mul_comm]]
      exact Finset.sum_congr rfl fun i h => by simp [B6410GroupedAlphabet.tailDepth,h]
    have ff : (∑ i∈F,B6410GroupedAlphabet.tailDepth E i)=1193*F.card := by
      rw [show 1193*F.card=∑ _i∈F,1193 by simp [Nat.mul_comm]]
      apply Finset.sum_congr rfl
      intro i hi
      have n : i∉E := fun h => Finset.disjoint_left.mp ef h hi
      simp [B6410GroupedAlphabet.tailDepth,n]
    rw [ee,ff]
    clear * - charge cF
    rcases charge with hch | ⟨he, hh, hb⟩ <;> omega
  have roots (z : K) (hz : z∈good) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    have bfit : B⊆Az z := by
      intro i hi
      apply (agree z (back hz) i).mpr
      rw [eval_linePow]
      exact order_three_fits f i (three i hi) z (safe z hz i (Finset.mem_union_right _ hi))
        (P z) (van z (back hz))
    have miss (i : I) (hi : i∈tails) (no : i∉Az z) :
        ((Tfun i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0 := by
      rw [lookup i hi,eval_linePow]
      rcases (twitness ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with fit|bad
      · exact False.elim (no ((agree z (back hz) i).mpr (by rw [eval_linePow]; exact fit)))
      · exact bad
    have load : B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*(Az z).card+(∑ i∈tails,B6410GroupedAlphabet.tailDepth E i)+7158*B.card := by
      have n : A≤(Az z).card := (data z (back hz)).fitSet ▸ (data z (back hz)).D.hAz_card
      have h1 : B6410GroupedAlphabet.WG<B6410GroupedAlphabet.mG*A+2386*75002 := by decide
      have h2 := Nat.mul_le_mul_left B6410GroupedAlphabet.mG n
      omega
    exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
      B6410GroupedAlphabet.mG 7158 B6410GroupedAlphabet.WG (Az z) tails B bfit Tfun (B6410GroupedAlphabet.tailDepth E)
      (fun i hi => (agree z (back hz) i).mp hi) Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
  have deficit (z : K) (hz : z∈good) :
      (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)-
        (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(8500:ℤ)*((Az z).card-1481386)≤178954771 := by
    have lo_each (i : I) (_ : i∈Az z) : (17000:ℤ)≤(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      have h1 : B6410GroupedAlphabet.mG≤B6410GroupedAlphabet.primary E F B i := by unfold B6410GroupedAlphabet.primary; omega
      have h2 := (P64LineOrder.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (B6410GroupedAlphabet.primary E F B i)).mp (Gord i)
      exact_mod_cast h1.trans h2
    have hsum : (Az z).card*(17000:ℤ)≤∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      calc (Az z).card*(17000:ℤ)=∑ _i∈Az z,(17000:ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum lo_each
    have hwt : (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤(25362516771:ℤ) := by exact_mod_cast Gwt
    linarith only [hsum,hwt]
  refine ⟨Sbad,1,fun _=>good,fun _=>ticketPrice q,fun _=>Finset.sdiff_subset,?_,?_,?_⟩
  · intro z hz
    by_cases bad : z∈Sbad
    · exact Finset.mem_union_left _ bad
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,bad⟩⟩)
  · intro _
    exact SliceTicket.lineOrder G 8500 B6410GroupedAlphabet.dG (B6410GroupedAlphabet.seedG q)
      B6410GroupedAlphabet.WG 178954771 (witnessGT q) (priced q hq) Gn Gd Gz Gwt roots deficit
  · simp only [Fin.sum_univ_one]
    have budget : 150004*(106*q)+ticketPrice q≤5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
      unfold escapeReserve denominatorReserve ticketPrice
      rcases hq with rfl|rfl <;> decide
    exact (Nat.add_le_add_right Sbad_count _).trans budget

theorem payment_or_small {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F<106*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨ twiceCharge f≤150003 := by
  by_cases big : 150004≤twiceCharge f
  · exact Or.inl (payment_of_large_charge hq f height big S P Az native)
  · exact Or.inr (by omega)

end ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet
