import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410BoostedTicket

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402HardFactor B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear
open B6407MixedTotal (three regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6401FactorBound (G_val)
open P64LineOrder (lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1481627+b*n₃)-1

noncomputable def depth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (m b : ℕ) (i : I) : ℕ :=
  m+if i∈three f then b else 0

def localCost (m s q T H k : ℕ) : ℤ :=
  (rankKerD m s:ℤ)*(T+1)-q*localMoment m s-
    ((rankKerD (m-k) (s-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) (s-1))

def groupedCost (m s b q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := localCost m s q T H 2
  2097152*c+n₀*(localCost m s q T H 0-c)+n₁*(localCost m s q T H 1-c)+
    n₃*(localCost (m+b) s q T H 3-c)

theorem cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,localCost (depth f m b i) s q T H (f.k i)) =
      groupedCost m s b q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  classical
  let c := localCost m s q T H 2
  have term (i : I) :
      localCost (depth f m b i) s q T H (f.k i) =
      c+(if f.k i=0 then localCost m s q T H 0-c else 0)+
        (if f.k i=1 then localCost m s q T H 1-c else 0)+
        (if f.k i=3 then localCost (m+b) s q T H 3-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;> simp [depth,three,k,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedCost,c]
  rfl

def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (m s b J T : ℕ) : Prop :=
  let H := mixed q f.F
  let W := weight m b (three f).card
  (∑ i,Fintype.card (Seeds (depth f m b i) s q T))+
    Fintype.card (TotalSlots wY (W-f.WF) (s-1) q (T-H) (J-5)) <
    Fintype.card (TotalSlots wY W s q T J)+
    ∑ i,Fintype.card (Seeds (depth f m b i-f.k i) (s-1) q (T-H))

theorem surplus_of_linear {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b J T : ℕ) (kern : ∀ i,f.k i≤3) (height : mixed q f.F≤T)
    (loc : q*(s+2*(m+b))≤T-mixed q f.F+1)
    (sourceRoom : wY*J≤weight m b (three f).card)
    (cofactorRoom : wY*(J-5)≤weight m b (three f).card-f.WF)
    (budget : let H := mixed q f.F; let W := weight m b (three f).card
      (linearDimension wY (W-f.WF) (s-1) q (T-H) (J-5) 2:ℤ)+
        2*groupedCost m s b q T H (count f.k 0) (count f.k 1) (count f.k 3) <
      (linearDimension wY W s q T J 1:ℤ)) :
    Surplus f m s b J T := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have depthLe (i : I) : depth f m b i≤m+b := by
    unfold depth
    split_ifs <;> omega
  have eq (i : I) :
      localCost (depth f m b i) s q T H (f.k i)=
        (Fintype.card (Seeds (depth f m b i) s q T):ℤ)-
          Fintype.card (Seeds (depth f m b i-f.k i) (s-1) q (T-H)) := by
    have a := Nat.mul_le_mul_left q (show s+2*depth f m b i≤s+2*(m+b) by have := depthLe i; omega)
    have b₀ := Nat.mul_le_mul_left q (show s-1+2*(depth f m b i-f.k i)≤s+2*(m+b) by have := depthLe i; omega)
    have r := seeds_exact (depth f m b i) s q T (a.trans (loc.trans (by omega)))
    have r' := seeds_exact (depth f m b i-f.k i) (s-1) q (T-H) (b₀.trans loc)
    have ht : H≤T := height
    unfold localCost
    zify [ht] at r r'
    omega
  have lower := (linearDimension_bounds wY W s q T J (by decide) sourceRoom).1
  have upper := (linearDimension_bounds wY (W-f.WF) (s-1) q (T-H) (J-5) (by decide) cofactorRoom).2
  dsimp only at budget
  rw [←cost_grouped f m s b T H kern] at budget
  simp only [eq,Finset.sum_sub_distrib,←Nat.cast_sum] at budget
  dsimp only [W,H] at lower upper budget
  unfold Surplus
  dsimp only
  omega

theorem labels_of_surplus {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (m s b J T Wmax Hmax Gmax cap : ℕ) (witness : B6407IntFarkas.CapWitness)
    (hm : 0<m) (hs : 1≤s) (height : mixed q f.F≤T)
    (kcap : ∀ i,f.k i≤3) (surplus : Surplus f m s b J T)
    (weightCap : weight m b (three f).card+s*(f.WF-(wY-1))≤Wmax)
    (seedCap : T+s*mixed q f.F≤Hmax)
    (price : B6410CapSound.allowance m (J+4*s) Wmax (s*Gmax) q Hmax cap witness=true)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤(Gmax:ℤ)) :
    S.card≤cap := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have budget := surplus
  unfold Surplus at budget
  rw [←f.fw] at budget
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩ := regular_capture_cleared
    (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs height BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (depth f m b) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481627 hm (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W,weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using budget)
  simp only [Fintype.card_fin,zero_mul] at exc
  have emp : E=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    roots z (by simp [emp]) (P z) (Az z) (deg z hz) (van z hz)
      (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
  have wt' : weightedSupportDegree Q wY≤W+s*(f.WF-(wY-1)) := by simpa using wt
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*m:ℤ)*((Az z).card-1481627)≤(s*Gmax:ℕ) := by
    have site (i : I) :
        (2*m:ℤ)+(if i∈three f then (2*b:ℤ) else 0)+(s:ℤ)*B6402ResidualGap.charge (f.k i)≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
      have o : resultantOrder (depth f m b i) (f.k i) s≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        simpa using ord i
      have k := kcap i
      unfold resultantOrder depth at o
      unfold B6402ResidualGap.charge
      rw [min_eq_left k]
      by_cases hi : i∈three f <;> simp only [hi,ite_true,ite_false,add_zero] at o ⊢ <;>
        interval_cases h : f.k i <;> simp [h] at o ⊢ <;> omega
    have sumL := Finset.sum_le_sum (fun i (_ : i∈Az z) => site i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
      Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
    simp only [nsmul_eq_mul] at sumL
    have cg : (f.WF : ℤ) - (1048574 : ℤ) - ∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ) =
        G_val f.WF f.k (Az z) := by
      have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
          (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
        have hk := kcap i
        interval_cases h : f.k i <;> simp [B6402ResidualGap.charge, h]
      have hsum : (∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ)) =
          -((Az z).filter fun i => f.k i = 0).card + ((Az z).filter fun i => f.k i = 1).card +
          3 * ((Az z).filter fun i => f.k i = 2).card + 5 * ((Az z).filter fun i => 3 ≤ f.k i).card := by
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        ring
      unfold G_val
      rw [hsum]
      push_cast
      rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
      ring
    have gg := gap z hz
    rw [←cg] at gg
    set t3 : ℕ := (three f).card
    have pos : 1≤2*(m*1481627+b*t3) := by
      have h1 : 1 ≤ m * 1481627 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481627 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481627 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481627 + b * t3) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub pos]
      push_cast
      ring
    push_cast [Nat.cast_sub hfl] at intW
    rw [hWeq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at intW
    push_cast at sumL ⊢
    nlinarith only [sumL,intW,mul_le_mul_of_nonneg_left gg (Int.natCast_nonneg s)]
  exact_mod_cast B6410CapSound.priced_labels u₀ u₁ m (J+4*s) Hmax Wmax (s*Gmax) q cap witness hq price
    Q qn (wt'.trans weightCap) qd (fun j a => (zcap j a).trans seedCap) S P Az deg root many agree bad deficit

theorem payment_of_surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b J T Wmax Hmax Gmax cap : ℕ) (witness : B6407IntFarkas.CapWitness)
    (hm : 0<m) (hs : 1≤s) (height : mixed q f.F≤T)
    (kcap : ∀ i,f.k i≤3) (surplus : Surplus f m s b J T)
    (weightCap : weight m b (three f).card+s*(f.WF-(wY-1))≤Wmax)
    (seedCap : T+s*mixed q f.F≤Hmax)
    (price : B6410CapSound.allowance m (J+4*s) Wmax (s*Gmax) q Hmax cap witness=true)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤(Gmax:ℤ)) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az cap := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have budget := surplus
  unfold Surplus at budget
  rw [←f.fw] at budget
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩ := regular_capture_cleared
    (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs height BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (depth f m b) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481627 hm (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W,weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using budget)
  simp only [Fintype.card_fin,zero_mul] at exc
  have emp : E=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    roots z (by simp [emp]) (P z) (Az z) (deg z hz) (van z hz)
      (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
  have wt' : weightedSupportDegree Q wY≤W+s*(f.WF-(wY-1)) := by simpa using wt
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*m:ℤ)*((Az z).card-1481627)≤(s*Gmax:ℕ) := by
    have site (i : I) :
        (2*m:ℤ)+(if i∈three f then (2*b:ℤ) else 0)+(s:ℤ)*B6402ResidualGap.charge (f.k i)≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
      have o : resultantOrder (depth f m b i) (f.k i) s≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        simpa using ord i
      have k := kcap i
      unfold resultantOrder depth at o
      unfold B6402ResidualGap.charge
      rw [min_eq_left k]
      by_cases hi : i∈three f <;> simp only [hi,ite_true,ite_false,add_zero] at o ⊢ <;>
        interval_cases h : f.k i <;> simp [h] at o ⊢ <;> omega
    have sumL := Finset.sum_le_sum (fun i (_ : i∈Az z) => site i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
      Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
    simp only [nsmul_eq_mul] at sumL
    have cg : (f.WF : ℤ) - (1048574 : ℤ) - ∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ) =
        G_val f.WF f.k (Az z) := by
      have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
          (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
        have hk := kcap i
        interval_cases h : f.k i <;> simp [B6402ResidualGap.charge, h]
      have hsum : (∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ)) =
          -((Az z).filter fun i => f.k i = 0).card + ((Az z).filter fun i => f.k i = 1).card +
          3 * ((Az z).filter fun i => f.k i = 2).card + 5 * ((Az z).filter fun i => 3 ≤ f.k i).card := by
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        ring
      unfold G_val
      rw [hsum]
      push_cast
      rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
      ring
    have gg := gap z hz
    rw [←cg] at gg
    set t3 : ℕ := (three f).card
    have pos : 1≤2*(m*1481627+b*t3) := by
      have h1 : 1 ≤ m * 1481627 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481627 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481627 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481627 + b * t3) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub pos]
      push_cast
      ring
    push_cast [Nat.cast_sub hfl] at intW
    rw [hWeq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at intW
    push_cast at sumL ⊢
    nlinarith only [sumL,intW,mul_le_mul_of_nonneg_left gg (Int.natCast_nonneg s)]
  have ticket : B6407NativeLabelAssembly.SliceTicket u₀ u₁ q S P Az cap :=
    B6407NativeLabelAssembly.SliceTicket.lineOrder Q m (J+4*s) Hmax Wmax (s*Gmax) witness
      price qn qd (fun j a => (zcap j a).trans seedCap) (wt'.trans weightCap) root
      (fun z hz => by simpa only [B6407HybridP64.A, Nat.cast_ofNat] using deficit z hz)
  refine ⟨∅, 1, fun _ => S, fun _ => cap, fun _ => subset_rfl, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hz⟩)
  · simp

end ProximityPrize.SubmissionBinaryLower.B6410BoostedTicket
namespace ProximityPrize.SubmissionBinaryLower.B6410SmallGate

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (three)
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem sourceSum256 : moments 1048575 574 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (256+d))=(98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel
private theorem sourceSum512 : moments 1048575 574 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (512+d))=(145150, 93029666, 97548540916539, 63339151603342869) := by decide +kernel
private theorem sourceSum768 : moments 1048575 574 768=(276478, 137768738, 144460790969403, 81329999498616213) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (768+d))=(147072, 131702912, 138100338777472, 124511005531664512) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 574 1024=(423550, 269471650, 282561129746875, 205841005030280725) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (1024+d))=(147072, 169353344, 177579640511872, 205325091026006144) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 574 1280=(570622, 438824994, 460140770258747, 411166096056286869) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (1280+d))=(147072, 207003776, 217058942246272, 306352579008360576) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 574 1536=(717694, 645828770, 677199712505019, 717518675064647445) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (1536+d))=(147072, 244654208, 256538243980672, 427593469478727808) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 574 1792=(864766, 890482978, 933737956485691, 1145112144543375253) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (1792+d))=(147072, 282304640, 296017545715072, 569047762437107840) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 574 2048=(1011838, 1172787618, 1229755502200763, 1714159906980483093) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (2048+d))=(147072, 319955072, 335496847449472, 730715457883500672) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 574 2304=(1158910, 1492742690, 1565252349650235, 2444875364863983765) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (2304+d))=(147072, 357605504, 374976149183872, 912596555817906304) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 574 2560=(1305982, 1850348194, 1940228498834107, 3357471920681890069) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (2560+d))=(147072, 395255936, 414455450918272, 1114691056240324736) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 574 2816=(1453054, 2245604130, 2354683949752379, 4472162976922214805) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (2816+d))=(147072, 432906368, 453934752652672, 1336998959150755968) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 574 3072=(1600126, 2678510498, 2808618702405051, 5809161936072970773) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (3072+d))=(147072, 470556800, 493414054387072, 1579520264549200000) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 574 3328=(1747198, 3149067298, 3302032756792123, 7388682200622170773) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (3328+d))=(147072, 508207232, 532893356121472, 1842254972435656832) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 574 3584=(1894270, 3657274530, 3834926112913595, 9230937173057827605) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (3584+d))=(147072, 545857664, 572372657855872, 2125203082810126464) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 574 3840=(2041342, 4203132194, 4407298770769467, 11356140255867954069) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (3840+d))=(147072, 583508096, 611851959590272, 2428364595672608896) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 574 4096=(2188414, 4786640290, 5019150730359739, 13784504851540562965) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (4096+d))=(147072, 621158528, 651331261324672, 2751739511023104128) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 574 4352=(2335486, 5407798818, 5670481991684411, 16536244362563667093) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (4352+d))=(147072, 658808960, 690810563059072, 3095327828861612160) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 574 4608=(2482558, 6066607778, 6361292554743483, 19631572191425279253) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (4608+d))=(147072, 696459392, 730289864793472, 3459129549188132992) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 574 4864=(2629630, 6763067170, 7091582419536955, 23090701740613412245) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (4864+d))=(147072, 734109824, 769769166527872, 3843144672002666624) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 574 5120=(2776702, 7497176994, 7861351586064827, 26933846412616078869) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (5120+d))=(147072, 771760256, 809248468262272, 4247373197305213056) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 574 5376=(2923774, 8268937250, 8670600054327099, 31181219609921291925) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (5376+d))=(147072, 809410688, 848727769996672, 4671815125095772288) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 574 5632=(3070846, 9078347938, 9519327824323771, 35853034735017064213) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (5632+d))=(147072, 847061120, 888207071731072, 5116470455374344320) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 574 5888=(3217918, 9925409058, 10407534896054843, 40969505190391408533) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (5888+d))=(147072, 884711552, 927686373465472, 5581339188140929152) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 574 6144=(3364990, 10810120610, 11335221269520315, 46550844378532337685) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (6144+d))=(147072, 922361984, 967165675199872, 6066421323395526784) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 574 6400=(3512062, 11732482594, 12302386944720187, 52617265701927864469) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (6400+d))=(147072, 960012416, 1006644976934272, 6571716861138137216) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 574 6656=(3659134, 12692495010, 13309031921654459, 59188982563066001685) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (6656+d))=(147072, 997662848, 1046124278668672, 7097225801368760448) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 574 6912=(3806206, 13690157858, 14355156200323131, 66286208364434762133) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (6912+d))=(147072, 1035313280, 1085603580403072, 7642948144087396480) := by decide +kernel
private theorem sourceSum7168 : moments 1048575 574 7168=(3953278, 14725471138, 15440759780726203, 73929156508522158613) := by
  rw [show 7168=6912+256 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (7168+d))=(147072, 1072963712, 1125082882137472, 8208883889294045312) := by decide +kernel
private theorem sourceSum7424 : moments 1048575 574 7424=(4100350, 15798434850, 16565842662863675, 82138040397816203925) := by
  rw [show 7424=7168+256 from rfl,moments_add,sourceSum7168,sourceChunk7168]
  decide +kernel
private theorem sourceChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (7424+d))=(147072, 1110614144, 1164562183871872, 8795033036988706944) := by decide +kernel
private theorem sourceSum7680 : moments 1048575 574 7680=(4247422, 16909048994, 17730404846735547, 90933073434804910869) := by
  rw [show 7680=7424+256 from rfl,moments_add,sourceSum7424,sourceChunk7424]
  decide +kernel
private theorem sourceChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (7680+d))=(147072, 1148264576, 1204041485606272, 9401395587171381376) := by decide +kernel
private theorem sourceSum7936 : moments 1048575 574 7936=(4394494, 18057313570, 18934446332341819, 100334469021976292245) := by
  rw [show 7936=7680+256 from rfl,moments_add,sourceSum7680,sourceChunk7680]
  decide +kernel
private theorem sourceChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (7936+d))=(147072, 1185915008, 1243520787340672, 10027971539842068608) := by decide +kernel
private theorem sourceSum8192 : moments 1048575 574 8192=(4541566, 19243228578, 20177967119682491, 110362440561818360853) := by
  rw [show 8192=7936+256 from rfl,moments_add,sourceSum7936,sourceChunk7936]
  decide +kernel
private theorem sourceChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (8192+d))=(147072, 1223565440, 1283000089075072, 10674760895000768640) := by decide +kernel
private theorem sourceSum8448 : moments 1048575 574 8448=(4688638, 20466794018, 21460967208757563, 121037201456819129493) := by
  rw [show 8448=8192+256 from rfl,moments_add,sourceSum8192,sourceChunk8192]
  decide +kernel
private theorem sourceChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (8448+d))=(147072, 1261215872, 1322479390809472, 11341763652647481472) := by decide +kernel
private theorem sourceSum8704 : moments 1048575 574 8704=(4835710, 21728009890, 22783446599567035, 132378965109466610965) := by
  rw [show 8704=8448+256 from rfl,moments_add,sourceSum8448,sourceChunk8448]
  decide +kernel
private theorem sourceChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (8704+d))=(147072, 1298866304, 1361958692543872, 12028979812782207104) := by decide +kernel
private theorem sourceSum8960 : moments 1048575 574 8960=(4982782, 23026876194, 24145405292110907, 144407944922248818069) := by
  rw [show 8960=8704+256 from rfl,moments_add,sourceSum8704,sourceChunk8704]
  decide +kernel
private theorem sourceChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (8960+d))=(147072, 1336516736, 1401437994278272, 12736409375404945536) := by decide +kernel
private theorem sourceSum9216 : moments 1048575 574 9216=(5129854, 24363392930, 25546843286389179, 157144354297653763605) := by
  rw [show 9216=8960+256 from rfl,moments_add,sourceSum8960,sourceChunk8960]
  decide +kernel
private theorem sourceChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (9216+d))=(147072, 1374167168, 1440917296012672, 13464052340515696768) := by decide +kernel
private theorem sourceSum9472 : moments 1048575 574 9472=(5276926, 25737560098, 26987760582401851, 170608406638169460373) := by
  rw [show 9472=9216+256 from rfl,moments_add,sourceSum9216,sourceChunk9216]
  decide +kernel
private theorem sourceChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (9472+d))=(147072, 1411817600, 1480396597747072, 14211908708114460800) := by decide +kernel
private theorem sourceSum9728 : moments 1048575 574 9728=(5423998, 27149377698, 28468157180148923, 184820315346283921173) := by
  rw [show 9728=9472+256 from rfl,moments_add,sourceSum9472,sourceChunk9472]
  decide +kernel
private theorem sourceChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (9728+d))=(147072, 1449468032, 1519875899481472, 14979978478201237632) := by decide +kernel
private theorem sourceSum9984 : moments 1048575 574 9984=(5571070, 28598845730, 29988033079630395, 199800293824485158805) := by
  rw [show 9984=9728+256 from rfl,moments_add,sourceSum9728,sourceChunk9728]
  decide +kernel
private theorem sourceChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (9984+d))=(147072, 1487118464, 1559355201215872, 15768261650776027264) := by decide +kernel
private theorem sourceSum10240 : moments 1048575 574 10240=(5718142, 30085964194, 31547388280846267, 215568555475261186069) := by
  rw [show 10240=9984+256 from rfl,moments_add,sourceSum9984,sourceChunk9984]
  decide +kernel
private theorem sourceChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (10240+d))=(147072, 1524768896, 1598834502950272, 16576758225838829696) := by decide +kernel
private theorem sourceSum10496 : moments 1048575 574 10496=(5865214, 31610733090, 33146222783796539, 232145313701100015765) := by
  rw [show 10496=10240+256 from rfl,moments_add,sourceSum10240,sourceChunk10240]
  decide +kernel
private theorem sourceChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (10496+d))=(147072, 1562419328, 1638313804684672, 17405468203389644928) := by decide +kernel
private theorem sourceSum10752 : moments 1048575 574 10752=(6012286, 33173152418, 34784536588481211, 249550781904489660693) := by
  rw [show 10752=10496+256 from rfl,moments_add,sourceSum10496,sourceChunk10496]
  decide +kernel
private theorem sourceChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (10752+d))=(147072, 1600069760, 1677793106419072, 18254391583428472960) := by decide +kernel
private theorem sourceSum11008 : moments 1048575 574 11008=(6159358, 34773222178, 36462329694900283, 267805173487918133653) := by
  rw [show 11008=10752+256 from rfl,moments_add,sourceSum10752,sourceChunk10752]
  decide +kernel
private theorem sourceChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (11008+d))=(147072, 1637720192, 1717272408153472, 19123528365955313792) := by decide +kernel
private theorem sourceSum11264 : moments 1048575 574 11264=(6306430, 36410942370, 38179602103053755, 286928701853873447445) := by
  rw [show 11264=11008+256 from rfl,moments_add,sourceSum11008,sourceChunk11008]
  decide +kernel
private theorem sourceChunk11264 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (11264+d))=(147072, 1675370624, 1756751709887872, 20012878550970167424) := by decide +kernel
private theorem sourceSum11520 : moments 1048575 574 11520=(6453502, 38086312994, 39936353812941627, 306941580404843614869) := by
  rw [show 11520=11264+256 from rfl,moments_add,sourceSum11264,sourceChunk11264]
  decide +kernel
private theorem sourceChunk11520 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (11520+d))=(147072, 1713021056, 1796231011622272, 20922442138473033856) := by decide +kernel
private theorem sourceSum11776 : moments 1048575 574 11776=(6600574, 39799334050, 41732584824563899, 327864022543316648725) := by
  rw [show 11776=11520+256 from rfl,moments_add,sourceSum11520,sourceChunk11520]
  decide +kernel
private theorem sourceChunk11776 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (11776+d))=(147072, 1750671488, 1835710313356672, 21852219128463913088) := by decide +kernel
private theorem sourceSum12032 : moments 1048575 574 12032=(6747646, 41550005538, 43568295137920571, 349716241671780561813) := by
  rw [show 12032=11776+256 from rfl,moments_add,sourceSum11776,sourceChunk11776]
  decide +kernel
private theorem sourceChunk12032 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (12032+d))=(147072, 1788321920, 1875189615091072, 22802209520942805120) := by decide +kernel
private theorem sourceSum12288 : moments 1048575 574 12288=(6894718, 43338327458, 45443484753011643, 372518451192723366933) := by
  rw [show 12288=12032+256 from rfl,moments_add,sourceSum12032,sourceChunk12032]
  decide +kernel
private theorem sourceChunk12288 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (12288+d))=(147072, 1825972352, 1914668916825472, 23772413315909709952) := by decide +kernel
private theorem sourceSum12544 : moments 1048575 574 12544=(7041790, 45164299810, 47358153669837115, 396290864508633076885) := by
  rw [show 12544=12288+256 from rfl,moments_add,sourceSum12288,sourceChunk12288]
  decide +kernel
private theorem sourceChunk12544 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (12544+d))=(147072, 1863622784, 1954148218559872, 24762830513364627584) := by decide +kernel
private theorem sourceSum12800 : moments 1048575 574 12800=(7188862, 47027922594, 49312301888396987, 421053695021997704469) := by
  rw [show 12800=12544+256 from rfl,moments_add,sourceSum12544,sourceChunk12544]
  decide +kernel
private theorem sourceChunk12800 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (12800+d))=(147072, 1901273216, 1993627520294272, 25773461113307558016) := by decide +kernel
private theorem sourceSum13056 : moments 1048575 574 13056=(7335934, 48929195810, 51305929408691259, 446827156135305262485) := by
  rw [show 13056=12800+256 from rfl,moments_add,sourceSum12800,sourceChunk12800]
  decide +kernel
private theorem sourceChunk13056 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (13056+d))=(147072, 1938923648, 2033106822028672, 26804305115738501248) := by decide +kernel
private theorem sourceSum13312 : moments 1048575 574 13312=(7483006, 50868119458, 53339036230719931, 473631461251043763733) := by
  rw [show 13312=13056+256 from rfl,moments_add,sourceSum13056,sourceChunk13056]
  decide +kernel
private theorem sourceChunk13312 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (13312+d))=(147072, 1976574080, 2072586123763072, 27855362520657457280) := by decide +kernel
private theorem sourceSum13568 : moments 1048575 574 13568=(7630078, 52844693538, 55411622354483003, 501486823771701221013) := by
  rw [show 13568=13312+256 from rfl,moments_add,sourceSum13312,sourceChunk13312]
  decide +kernel
private theorem sourceChunk13568 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (13568+d))=(147072, 2014224512, 2112065425497472, 28926633328064426112) := by decide +kernel
private theorem sourceSum13824 : moments 1048575 574 13824=(7777150, 54858918050, 57523687779980475, 530413457099765647125) := by
  rw [show 13824=13568+256 from rfl,moments_add,sourceSum13568,sourceChunk13568]
  decide +kernel
private theorem sourceChunk13824 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (13824+d))=(147072, 2051874944, 2151544727231872, 30018117537959407744) := by decide +kernel
private theorem sourceSum14080 : moments 1048575 574 14080=(7924222, 56910792994, 59675232507212347, 560431574637725054869) := by
  rw [show 14080=13824+256 from rfl,moments_add,sourceSum13824,sourceChunk13824]
  decide +kernel
private theorem sourceChunk14080 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (14080+d))=(147072, 2089525376, 2191024028966272, 31129815150342402176) := by decide +kernel
private theorem sourceSum14336 : moments 1048575 574 14336=(8071294, 59000318370, 61866256536178619, 591561389788067457045) := by
  rw [show 14336=14080+256 from rfl,moments_add,sourceSum14080,sourceChunk14080]
  decide +kernel
private theorem sourceChunk14336 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (14336+d))=(147072, 2127175808, 2230503330700672, 32261726165213409408) := by decide +kernel
private theorem sourceSum14592 : moments 1048575 574 14592=(8218366, 61127494178, 64096759866879291, 623823115953280866453) := by
  rw [show 14592=14336+256 from rfl,moments_add,sourceSum14336,sourceChunk14336]
  decide +kernel
private theorem sourceChunk14592 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (14592+d))=(147072, 2164826240, 2269982632435072, 33413850582572429440) := by decide +kernel
private theorem sourceSum14848 : moments 1048575 574 14848=(8365438, 63292320418, 66366742499314363, 657236966535853295893) := by
  rw [show 14848=14592+256 from rfl,moments_add,sourceSum14592,sourceChunk14592]
  decide +kernel
private theorem sourceChunk14848 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (14848+d))=(147072, 2202476672, 2309461934169472, 34586188402419462272) := by decide +kernel
private theorem sourceSum15104 : moments 1048575 574 15104=(8512510, 65494797090, 68676204433483835, 691823154938272758165) := by
  rw [show 15104=14848+256 from rfl,moments_add,sourceSum14848,sourceChunk14848]
  decide +kernel
private theorem sourceChunk15104 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (15104+d))=(147072, 2240127104, 2348941235903872, 35778739624754507904) := by decide +kernel
private theorem sourceSum15360 : moments 1048575 574 15360=(8659582, 67734924194, 71025145669387707, 727601894563027266069) := by
  rw [show 15360=15104+256 from rfl,moments_add,sourceSum15104,sourceChunk15104]
  decide +kernel
private theorem sourceChunk15360 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (15360+d))=(147072, 2277777536, 2388420537638272, 36991504249577566336) := by decide +kernel
private theorem sourceSum15616 : moments 1048575 574 15616=(8806654, 70012701730, 73413566207025979, 764593398812604832405) := by
  rw [show 15616=15360+256 from rfl,moments_add,sourceSum15360,sourceChunk15360]
  decide +kernel
private theorem sourceChunk15616 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (15616+d))=(147072, 2315427968, 2427899839372672, 38224482276888637568) := by decide +kernel
private theorem sourceSum15872 : moments 1048575 574 15872=(8953726, 72328129698, 75841466046398651, 802817881089493469973) := by
  rw [show 15872=15616+256 from rfl,moments_add,sourceSum15616,sourceChunk15616]
  decide +kernel
private theorem sourceChunk15872 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (15872+d))=(147072, 2353078400, 2467379141107072, 39477673706687721600) := by decide +kernel
private theorem sourceSum16128 : moments 1048575 574 16128=(9100798, 74681208098, 78308845187505723, 842295554796181191573) := by
  rw [show 16128=15872+256 from rfl,moments_add,sourceSum15872,sourceChunk15872]
  decide +kernel
private theorem sourceChunk16128 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (16128+d))=(147072, 2390728832, 2506858442841472, 40751078538974818432) := by decide +kernel
private theorem sourceSum16384 : moments 1048575 574 16384=(9247870, 77071936930, 80815703630347195, 883046633335156010005) := by
  rw [show 16384=16128+256 from rfl,moments_add,sourceSum16128,sourceChunk16128]
  decide +kernel
private theorem sourceChunk16384 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (16384+d))=(147072, 2428379264, 2546337744575872, 42044696773749928064) := by decide +kernel
private theorem sourceSum16640 : moments 1048575 574 16640=(9394942, 79500316194, 83362041374923067, 925091330108905938069) := by
  rw [show 16640=16384+256 from rfl,moments_add,sourceSum16384,sourceChunk16384]
  decide +kernel
private theorem sourceChunk16640 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (16640+d))=(147072, 2466029696, 2585817046310272, 43358528411013050496) := by decide +kernel
private theorem sourceSum16896 : moments 1048575 574 16896=(9542014, 81966345890, 85947858421233339, 968449858519918988565) := by
  rw [show 16896=16640+256 from rfl,moments_add,sourceSum16640,sourceChunk16640]
  decide +kernel
private theorem sourceChunk16896 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (16896+d))=(147072, 2503680128, 2625296348044672, 44692573450764185728) := by decide +kernel
private theorem sourceSum17152 : moments 1048575 574 17152=(9689086, 84470026018, 88573154769278011, 1013142431970683174293) := by
  rw [show 17152=16896+256 from rfl,moments_add,sourceSum16896,sourceChunk16896]
  decide +kernel
private theorem sourceChunk17152 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (17152+d))=(147072, 2541330560, 2664775649779072, 46046831893003333760) := by decide +kernel
private theorem sourceSum17408 : moments 1048575 574 17408=(9836158, 87011356578, 91237930419057083, 1059189263863686508053) := by
  rw [show 17408=17152+256 from rfl,moments_add,sourceSum17152,sourceChunk17152]
  decide +kernel
private theorem sourceChunk17408 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (17408+d))=(147072, 2578980992, 2704254951513472, 47421303737730494592) := by decide +kernel
private theorem sourceSum17664 : moments 1048575 574 17664=(9983230, 89590337570, 93942185370570555, 1106610567601417002645) := by
  rw [show 17664=17408+256 from rfl,moments_add,sourceSum17408,sourceChunk17408]
  decide +kernel
private theorem sourceChunk17664 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (17664+d))=(147072, 2616631424, 2743734253247872, 48815988984945668224) := by decide +kernel
private theorem sourceSum17920 : moments 1048575 574 17920=(10130302, 92206968994, 96685919623818427, 1155426556586362670869) := by
  rw [show 17920=17664+256 from rfl,moments_add,sourceSum17664,sourceChunk17664]
  decide +kernel
private theorem sourceChunk17920 : (∑ d∈Finset.range 256,momentsAt 1048575 574 (17920+d))=(147072, 2654281856, 2783213554982272, 50230887634648854656) := by decide +kernel
private theorem sourceSum18176 : moments 1048575 574 18176=(10277374, 94861250850, 99469133178800699, 1205657444221011525525) := by
  rw [show 18176=17920+256 from rfl,moments_add,sourceSum17920,sourceChunk17920]
  decide +kernel
private theorem sourceChunk18176 : (∑ d∈Finset.range 193,momentsAt 1048575 574 (18176+d))=(110879, 2025981088, 2124393087554879, 38817271385454333088) := by decide +kernel
private theorem sourceSum18369 : moments 1048575 574 18369=(10388253, 96887231938, 101593526266355578, 1244474715606465858613) := by
  rw [show 18369=18176+193 from rfl,moments_add,sourceSum18176,sourceChunk18176]
  decide +kernel
private theorem sourceMoments : moments 1048575 574 18369=(10388253, 96887231938, 101593526266355578, 1244474715606465858613) := sourceSum18369
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 573 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (256+d))=(98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 573 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (512+d))=(144956, 92899686, 97412247249298, 63247196910038599) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 573 768=(276284, 137638758, 144324497302162, 81238044805311943) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (768+d))=(146816, 131473792, 137860089420288, 124294516432357632) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 573 1024=(423100, 269112550, 282184586722450, 205532561237669575) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (1024+d))=(146816, 169058688, 177270671743488, 204968002048968960) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 573 1280=(569916, 438171238, 459455258465938, 410500563286638535) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (1280+d))=(146816, 206643584, 216681254066688, 305819705815058688) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 573 1536=(716732, 644814822, 676136512532626, 716320269101697223) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (1536+d))=(146816, 244228480, 256091836389888, 426849627730626816) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 573 1792=(863548, 889043302, 932228348922514, 1143169896832324039) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (1792+d))=(146816, 281813376, 295502418713088, 568057767795673344) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 573 2048=(1010364, 1170856678, 1227730767635602, 1711227664627997383) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (2048+d))=(146816, 319398272, 334913001036288, 729444126010198272) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 573 2304=(1157180, 1490254950, 1562643768671890, 2440671790638195655) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (2304+d))=(146816, 356983168, 374323583359488, 911008702374201600) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 573 2560=(1303996, 1847238118, 1936967352031378, 3351680493012397255) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (2560+d))=(146816, 394568064, 413734165682688, 1112751496887683328) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 573 2816=(1450812, 2241806182, 2350701517714066, 4464431989900080583) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (2816+d))=(146816, 432152960, 453144748005888, 1334672509550643456) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 573 3072=(1597628, 2673959142, 2803846265719954, 5799104499450724039) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (3072+d))=(146816, 469737856, 492555330329088, 1576771740363081984) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 573 3328=(1744444, 3143696998, 3296401596049042, 7375876239813806023) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (3328+d))=(146816, 507322752, 531965912652288, 1839049189324998912) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 573 3584=(1891260, 3651019750, 3828367508701330, 9214925429138804935) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (3584+d))=(146816, 544907648, 571376494975488, 2121504856436394240) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 573 3840=(2038076, 4195927398, 4399744003676818, 11336430285575199175) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (3840+d))=(146816, 582492544, 610787077298688, 2424138741697267968) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 573 4096=(2184892, 4778419942, 5010531080975506, 13760569027272467143) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (4096+d))=(146816, 620077440, 650197659621888, 2746950845107620096) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 573 4352=(2331708, 5398497382, 5660728740597394, 16507519872380087239) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (4352+d))=(146816, 657662336, 689608241945088, 3089941166667450624) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 573 4608=(2478524, 6056159718, 6350336982542482, 19597461039047537863) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (4608+d))=(146816, 695247232, 729018824268288, 3453109706376759552) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 573 4864=(2625340, 6751406950, 7079355806810770, 23050570745424297415) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (4864+d))=(146816, 732832128, 768429406591488, 3836456464235546880) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 573 5120=(2772156, 7484239078, 7847785213402258, 26887027209659844295) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (5120+d))=(146816, 770417024, 807839988914688, 4239981440243812608) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 573 5376=(2918972, 8254656102, 8655625202316946, 31127008649903656903) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (5376+d))=(146816, 808001920, 847250571237888, 4663684634401556736) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 573 5632=(3065788, 9062658022, 9502875773554834, 35790693284305213639) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (5632+d))=(146816, 845586816, 886661153561088, 5107566046708779264) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 573 5888=(3212604, 9908244838, 10389536927115922, 40898259331013992903) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (5888+d))=(146816, 883171712, 926071735884288, 5571625677165480192) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 573 6144=(3359420, 10791416550, 11315608663000210, 46469885008179473095) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (6144+d))=(146816, 920756608, 965482318207488, 6055863525771659520) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 573 6400=(3506236, 11712173158, 12281090981207698, 52525748533951132615) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (6400+d))=(146816, 958341504, 1004892900530688, 6560279592527317248) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 573 6656=(3653052, 12670514662, 13285983881738386, 59086028126478449863) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (6656+d))=(146816, 995926400, 1044303482853888, 7084873877432453376) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 573 6912=(3799868, 13666441062, 14330287364592274, 66170902003910903239) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (6912+d))=(146816, 1033511296, 1083714065177088, 7629646380487067904) := by decide +kernel
private theorem cofactorSum7168 : moments 1048575 573 7168=(3946684, 14699952358, 15414001429769362, 73800548384397971143) := by
  rw [show 7168=6912+256 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (7168+d))=(146816, 1071096192, 1123124647500288, 8194597101691160832) := by decide +kernel
private theorem cofactorSum7424 : moments 1048575 573 7424=(4093500, 15771048550, 16537126077269650, 81995145486089131975) := by
  rw [show 7424=7168+256 from rfl,moments_add,cofactorSum7168,cofactorChunk7168]
  decide +kernel
private theorem cofactorChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (7424+d))=(146816, 1108681088, 1162535229823488, 8779726041044732160) := by decide +kernel
private theorem cofactorSum7680 : moments 1048575 573 7680=(4240316, 16879729638, 17699661307093138, 90774871527133864135) := by
  rw [show 7680=7424+256 from rfl,moments_add,cofactorSum7424,cofactorChunk7424]
  decide +kernel
private theorem cofactorChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (7680+d))=(146816, 1146265984, 1201945812146688, 9385033198547781888) := by decide +kernel
private theorem cofactorSum7936 : moments 1048575 573 7936=(4387132, 18025995622, 18901607119239826, 100159904725681646023) := by
  rw [show 7936=7680+256 from rfl,moments_add,cofactorSum7680,cofactorChunk7680]
  decide +kernel
private theorem cofactorChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (7936+d))=(146816, 1183850880, 1241356394469888, 10010518574200310016) := by decide +kernel
private theorem cofactorSum8192 : moments 1048575 573 8192=(4533948, 19209846502, 20142963513709714, 110170423299881956039) := by
  rw [show 8192=7936+256 from rfl,moments_add,cofactorSum7936,cofactorChunk7936]
  decide +kernel
private theorem cofactorChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (8192+d))=(146816, 1221435776, 1280766976793088, 10656182168002316544) := by decide +kernel
private theorem cofactorSum8448 : moments 1048575 573 8448=(4680764, 20431282278, 21423730490502802, 120826605467884272583) := by
  rw [show 8448=8192+256 from rfl,moments_add,cofactorSum8192,cofactorChunk8192]
  decide +kernel
private theorem cofactorChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (8448+d))=(146816, 1259020672, 1320177559116288, 11322023979953801472) := by decide +kernel
private theorem cofactorSum8704 : moments 1048575 573 8704=(4827580, 21690302950, 22743908049619090, 132148629447838074055) := by
  rw [show 8704=8448+256 from rfl,moments_add,cofactorSum8448,cofactorChunk8448]
  decide +kernel
private theorem cofactorChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (8704+d))=(146816, 1296605568, 1359588141439488, 12008044010054764800) := by decide +kernel
private theorem cofactorSum8960 : moments 1048575 573 8960=(4974396, 22986908518, 24103496191058578, 144156673457892838855) := by
  rw [show 8960=8704+256 from rfl,moments_add,cofactorSum8704,cofactorChunk8704]
  decide +kernel
private theorem cofactorChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (8960+d))=(146816, 1334190464, 1398998723762688, 12714242258305206528) := by decide +kernel
private theorem cofactorSum9216 : moments 1048575 573 9216=(5121212, 24321098982, 25502494914821266, 156870915716198045383) := by
  rw [show 9216=8960+256 from rfl,moments_add,cofactorSum8960,cofactorChunk8960]
  decide +kernel
private theorem cofactorChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (9216+d))=(146816, 1371775360, 1438409306085888, 13440618724705126656) := by decide +kernel
private theorem cofactorSum9472 : moments 1048575 573 9472=(5268028, 25692874342, 26940904220907154, 170311534440903172039) := by
  rw [show 9472=9216+256 from rfl,moments_add,cofactorSum9216,cofactorChunk9216]
  decide +kernel
private theorem cofactorChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (9472+d))=(146816, 1409360256, 1477819888409088, 14187173409254525184) := by decide +kernel
private theorem cofactorSum9728 : moments 1048575 573 9728=(5414844, 27102234598, 28418724109316242, 184498707850157697223) := by
  rw [show 9728=9472+256 from rfl,moments_add,cofactorSum9472,cofactorChunk9472]
  decide +kernel
private theorem cofactorChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (9728+d))=(146816, 1446945152, 1517230470732288, 14953906311953402112) := by decide +kernel
private theorem cofactorSum9984 : moments 1048575 573 9984=(5561660, 28549179750, 29935954580048530, 199452614162111099335) := by
  rw [show 9984=9728+256 from rfl,moments_add,cofactorSum9728,cofactorChunk9728]
  decide +kernel
private theorem cofactorChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (9984+d))=(146816, 1484530048, 1556641053055488, 15740817432801757440) := by decide +kernel
private theorem cofactorSum10240 : moments 1048575 573 10240=(5708476, 30033709798, 31492595633104018, 215193431594912856775) := by
  rw [show 10240=9984+256 from rfl,moments_add,cofactorSum9984,cofactorChunk9984]
  decide +kernel
private theorem cofactorChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (10240+d))=(146816, 1522114944, 1596051635378688, 16547906771799591168) := by decide +kernel
private theorem cofactorSum10496 : moments 1048575 573 10496=(5855292, 31555824742, 33088647268482706, 231741338366712447943) := by
  rw [show 10496=10240+256 from rfl,moments_add,cofactorSum10240,cofactorChunk10240]
  decide +kernel
private theorem cofactorChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (10496+d))=(146816, 1559699840, 1635462217701888, 17375174328946903296) := by decide +kernel
private theorem cofactorSum10752 : moments 1048575 573 10752=(6002108, 33115524582, 34724109486184594, 249116512695659351239) := by
  rw [show 10752=10496+256 from rfl,moments_add,cofactorSum10496,cofactorChunk10496]
  decide +kernel
private theorem cofactorChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (10752+d))=(146816, 1597284736, 1674872800025088, 18222620104243693824) := by decide +kernel
private theorem cofactorSum11008 : moments 1048575 573 11008=(6148924, 34712809318, 36398982286209682, 267339132799903045063) := by
  rw [show 11008=10752+256 from rfl,moments_add,cofactorSum10752,cofactorChunk10752]
  decide +kernel
private theorem cofactorChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (11008+d))=(146816, 1634869632, 1714283382348288, 19090244097689962752) := by decide +kernel
private theorem cofactorSum11264 : moments 1048575 573 11264=(6295740, 36347678950, 38113265668557970, 286429376897593007815) := by
  rw [show 11264=11008+256 from rfl,moments_add,cofactorSum11008,cofactorChunk11008]
  decide +kernel
private theorem cofactorChunk11264 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (11264+d))=(146816, 1672454528, 1753693964671488, 19978046309285710080) := by decide +kernel
private theorem cofactorSum11520 : moments 1048575 573 11520=(6442556, 38020133478, 39866959633229458, 306407423206878717895) := by
  rw [show 11520=11264+256 from rfl,moments_add,cofactorSum11264,cofactorChunk11264]
  decide +kernel
private theorem cofactorChunk11520 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (11520+d))=(146816, 1710039424, 1793104546994688, 20886026739030935808) := by decide +kernel
private theorem cofactorSum11776 : moments 1048575 573 11776=(6589372, 39730172902, 41660064180224146, 327293449945909653703) := by
  rw [show 11776=11520+256 from rfl,moments_add,cofactorSum11520,cofactorChunk11520]
  decide +kernel
private theorem cofactorChunk11776 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (11776+d))=(146816, 1747624320, 1832515129317888, 21814185386925639936) := by decide +kernel
private theorem cofactorSum12032 : moments 1048575 573 12032=(6736188, 41477797222, 43492579309542034, 349107635332835293639) := by
  rw [show 12032=11776+256 from rfl,moments_add,cofactorSum11776,cofactorChunk11776]
  decide +kernel
private theorem cofactorChunk12032 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (12032+d))=(146816, 1785209216, 1871925711641088, 22762522252969822464) := by decide +kernel
private theorem cofactorSum12288 : moments 1048575 573 12288=(6883004, 43263006438, 45364505021183122, 371870157585805116103) := by
  rw [show 12288=12032+256 from rfl,moments_add,cofactorSum12032,cofactorChunk12032]
  decide +kernel
private theorem cofactorChunk12288 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (12288+d))=(146816, 1822794112, 1911336293964288, 23731037337163483392) := by decide +kernel
private theorem cofactorSum12544 : moments 1048575 573 12544=(7029820, 45085800550, 47275841315147410, 395601194922968599495) := by
  rw [show 12544=12288+256 from rfl,moments_add,cofactorSum12288,cofactorChunk12288]
  decide +kernel
private theorem cofactorChunk12544 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (12544+d))=(146816, 1860379008, 1950746876287488, 24719730639506622720) := by decide +kernel
private theorem cofactorSum12800 : moments 1048575 573 12800=(7176636, 46946179558, 49226588191434898, 420320925562475222215) := by
  rw [show 12800=12544+256 from rfl,moments_add,cofactorSum12544,cofactorChunk12544]
  decide +kernel
private theorem cofactorChunk12800 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (12800+d))=(146816, 1897963904, 1990157458610688, 25728602159999240448) := by decide +kernel
private theorem cofactorSum13056 : moments 1048575 573 13056=(7323452, 48844143462, 51216745650045586, 446049527722474462663) := by
  rw [show 13056=12800+256 from rfl,moments_add,cofactorSum12800,cofactorChunk12800]
  decide +kernel
private theorem cofactorChunk13056 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (13056+d))=(146816, 1935548800, 2029568040933888, 26757651898641336576) := by decide +kernel
private theorem cofactorSum13312 : moments 1048575 573 13312=(7470268, 50779692262, 53246313690979474, 472807179621115799239) := by
  rw [show 13312=13056+256 from rfl,moments_add,cofactorSum13056,cofactorChunk13056]
  decide +kernel
private theorem cofactorChunk13312 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (13312+d))=(146816, 1973133696, 2068978623257088, 27806879855432911104) := by decide +kernel
private theorem cofactorSum13568 : moments 1048575 573 13568=(7617084, 52752825958, 55315292314236562, 500614059476548710343) := by
  rw [show 13568=13312+256 from rfl,moments_add,cofactorSum13312,cofactorChunk13312]
  decide +kernel
private theorem cofactorChunk13568 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (13568+d))=(146816, 2010718592, 2108389205580288, 28876286030373964032) := by decide +kernel
private theorem cofactorSum13824 : moments 1048575 573 13824=(7763900, 54763544550, 57423681519816850, 529490345506922674375) := by
  rw [show 13824=13568+256 from rfl,moments_add,cofactorSum13568,cofactorChunk13568]
  decide +kernel
private theorem cofactorChunk13824 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (13824+d))=(146816, 2048303488, 2147799787903488, 29965870423464495360) := by decide +kernel
private theorem cofactorSum14080 : moments 1048575 573 14080=(7910716, 56811848038, 59571481307720338, 559456215930387169735) := by
  rw [show 14080=13824+256 from rfl,moments_add,cofactorSum13824,cofactorChunk13824]
  decide +kernel
private theorem cofactorChunk14080 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (14080+d))=(146816, 2085888384, 2187210370226688, 31075633034704505088) := by decide +kernel
private theorem cofactorSum14336 : moments 1048575 573 14336=(8057532, 58897736422, 61758691677947026, 590531848965091674823) := by
  rw [show 14336=14080+256 from rfl,moments_add,cofactorSum14080,cofactorChunk14080]
  decide +kernel
private theorem cofactorChunk14336 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (14336+d))=(146816, 2123473280, 2226620952549888, 32205573864093993216) := by decide +kernel
private theorem cofactorSum14592 : moments 1048575 573 14592=(8204348, 61021209702, 63985312630496914, 622737422829185668039) := by
  rw [show 14592=14336+256 from rfl,moments_add,cofactorSum14336,cofactorChunk14336]
  decide +kernel
private theorem cofactorChunk14592 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (14592+d))=(146816, 2161058176, 2266031534873088, 33355692911632959744) := by decide +kernel
private theorem cofactorSum14848 : moments 1048575 573 14848=(8351164, 63182267878, 66251344165370002, 656093115740818627783) := by
  rw [show 14848=14592+256 from rfl,moments_add,cofactorSum14592,cofactorChunk14592]
  decide +kernel
private theorem cofactorChunk14848 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (14848+d))=(146816, 2198643072, 2305442117196288, 34525990177321404672) := by decide +kernel
private theorem cofactorSum15104 : moments 1048575 573 15104=(8497980, 65380910950, 68556786282566290, 690619105918140032455) := by
  rw [show 15104=14848+256 from rfl,moments_add,cofactorSum14848,cofactorChunk14848]
  decide +kernel
private theorem cofactorChunk15104 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (15104+d))=(146816, 2236227968, 2344852699519488, 35716465661159328000) := by decide +kernel
private theorem cofactorSum15360 : moments 1048575 573 15360=(8644796, 67617138918, 70901638982085778, 726335571579299360455) := by
  rw [show 15360=15104+256 from rfl,moments_add,cofactorSum15104,cofactorChunk15104]
  decide +kernel
private theorem cofactorChunk15360 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (15360+d))=(146816, 2273812864, 2384263281842688, 36927119363146729728) := by decide +kernel
private theorem cofactorSum15616 : moments 1048575 573 15616=(8791612, 69890951782, 73285902263928466, 763262690942446090183) := by
  rw [show 15616=15360+256 from rfl,moments_add,cofactorSum15360,cofactorChunk15360]
  decide +kernel
private theorem cofactorChunk15616 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (15616+d))=(146816, 2311397760, 2423673864165888, 38157951283283609856) := by decide +kernel
private theorem cofactorSum15872 : moments 1048575 573 15872=(8938428, 72202349542, 75709576128094354, 801420642225729700039) := by
  rw [show 15872=15616+256 from rfl,moments_add,cofactorSum15616,cofactorChunk15616]
  decide +kernel
private theorem cofactorChunk15872 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (15872+d))=(146816, 2348982656, 2463084446489088, 39408961421569968384) := by decide +kernel
private theorem cofactorSum16128 : moments 1048575 573 16128=(9085244, 74551332198, 78172660574583442, 840829603647299668423) := by
  rw [show 16128=15872+256 from rfl,moments_add,cofactorSum15872,cofactorChunk15872]
  decide +kernel
private theorem cofactorChunk16128 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (16128+d))=(146816, 2386567552, 2502495028812288, 40680149778005805312) := by decide +kernel
private theorem cofactorSum16384 : moments 1048575 573 16384=(9232060, 76937899750, 80675155603395730, 881509753425305473735) := by
  rw [show 16384=16128+256 from rfl,moments_add,cofactorSum16128,cofactorChunk16128]
  decide +kernel
private theorem cofactorChunk16384 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (16384+d))=(146816, 2424152448, 2541905611135488, 41971516352591120640) := by decide +kernel
private theorem cofactorSum16640 : moments 1048575 573 16640=(9378876, 79362052198, 83217061214531218, 923481269777896594375) := by
  rw [show 16640=16384+256 from rfl,moments_add,cofactorSum16384,cofactorChunk16384]
  decide +kernel
private theorem cofactorChunk16640 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (16640+d))=(146816, 2461737344, 2581316193458688, 43283061145325914368) := by decide +kernel
private theorem cofactorSum16896 : moments 1048575 573 16896=(9525692, 81823789542, 85798377407989906, 966764330923222508743) := by
  rw [show 16896=16640+256 from rfl,moments_add,cofactorSum16640,cofactorChunk16640]
  decide +kernel
private theorem cofactorChunk16896 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (16896+d))=(146816, 2499322240, 2620726775781888, 44614784156210186496) := by decide +kernel
private theorem cofactorSum17152 : moments 1048575 573 17152=(9672508, 84323111782, 88419104183771794, 1011379115079432695239) := by
  rw [show 17152=16896+256 from rfl,moments_add,cofactorSum16896,cofactorChunk16896]
  decide +kernel
private theorem cofactorChunk17152 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (17152+d))=(146816, 2536907136, 2660137358105088, 45966685385243937024) := by decide +kernel
private theorem cofactorSum17408 : moments 1048575 573 17408=(9819324, 86860018918, 91079241541876882, 1057345800464676632263) := by
  rw [show 17408=17152+256 from rfl,moments_add,cofactorSum17152,cofactorChunk17152]
  decide +kernel
private theorem cofactorChunk17408 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (17408+d))=(146816, 2574492032, 2699547940428288, 47338764832427165952) := by decide +kernel
private theorem cofactorSum17664 : moments 1048575 573 17664=(9966140, 89434510950, 93778789482305170, 1104684565297103798215) := by
  rw [show 17664=17408+256 from rfl,moments_add,cofactorSum17408,cofactorChunk17408]
  decide +kernel
private theorem cofactorChunk17664 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (17664+d))=(146816, 2612076928, 2738958522751488, 48731022497759873280) := by decide +kernel
private theorem cofactorSum17920 : moments 1048575 573 17920=(10112956, 92046587878, 96517748005056658, 1153415587794863671495) := by
  rw [show 17920=17664+256 from rfl,moments_add,cofactorSum17664,cofactorChunk17664]
  decide +kernel
private theorem cofactorChunk17920 : (∑ d∈Finset.range 256,momentsAt 1048575 573 (17920+d))=(146816, 2649661824, 2778369105074688, 50143458381242059008) := by decide +kernel
private theorem cofactorSum18176 : moments 1048575 573 18176=(10259772, 94696249702, 99296117110131346, 1203559046176105730503) := by
  rw [show 18176=17920+256 from rfl,moments_add,cofactorSum17920,cofactorChunk17920]
  decide +kernel
private theorem cofactorChunk18176 : (∑ d∈Finset.range 188,momentsAt 1048575 573 (18176+d))=(107818, 1969780998, 2065463079114924, 37735311600268902912) := by decide +kernel
private theorem cofactorSum18364 : moments 1048575 573 18364=(10367590, 96666030700, 101361580189246270, 1241294357776374633415) := by
  rw [show 18364=18176+188 from rfl,moments_add,cofactorSum18176,cofactorChunk18176]
  decide +kernel
private theorem cofactorMoments : moments 1048575 573 18364=(10367590, 96666030700, 101361580189246270, 1241294357776374633415) := cofactorSum18364
private theorem local_1998_359 : rankKerD 6498 573=23181945623 ∧ localMoment 6498 573=104906942076305 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1999_359 : rankKerD 6499 573=23189235525 ∧ localMoment 6499 573=104955380626550 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_359 : rankKerD 6500 573=23196526574 ∧ localMoment 6500 573=105003834085501 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_360 : rankKerD 6500 574=23235216525 ∧ localMoment 6500 574=105186952500825 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2697_359 : rankKerD 8893 573=43929497718 ∧ localMoment 8893 573=268903605687380 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2700_360 : rankKerD 8896 574=44033817919 ∧ localMoment 8896 574=269645213416145 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((300000000*(q:ℤ)+1)*10388253-q*96887231938)-
    ((300000000*(q:ℤ)+1)*101593526266355578-q*1244474715606465858613)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((300000000*(q:ℤ)-H+1)*10367590-q*96666030700)-
    ((300000000*(q:ℤ)-H+1)*101361580189246270-q*1241294357776374633415)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 19261150999+4792*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 6500 574 2396 q (300000000*q) H n₀ n₁ n₃

private theorem margin_affine (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin q (5*q) WF n₀ n₁ n₃) (b : 0<margin q (106*q) WF n₀ n₁ n₃) :
    0<margin q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin q (106*q) WF n₀ n₁ n₃ := by
    unfold margin sourcePart cofactorPart groupedCost localCost
    push_cast
    ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a
    have b' := mul_nonneg z1 b.le
    omega
  · have a' := mul_nonneg z0 a.le
    have b' := mul_pos h b
    omega

private theorem small_gate_arith (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5540540) :
    let W := weight 6500 2396 c3
    let T := 300000000 * q
    H ≤ T ∧ q * (574 + 2 * (6500 + 2396)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 18368 ≤ W ∧ wY * (18368 - 5) ≤ W - wf ∧
      q * 18368 ≤ T + 1 ∧ q * (18368 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 19261150999 + 4792 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (6500 * 1481627 + 2396 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5540540)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 6500 574 2396 18368 (300000000*q) := by
  let W := weight 6500 2396 (three f).card
  let H := mixed q f.F
  let T := 300000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := small_gate_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=19261150999+4792*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 574 q T 18368 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 573 q (T-H) 18363 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 574 q T 18368 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 574 q (300000000*q) 18368 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 573 q (T-H) 18363 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 573 q (300000000*q - H) 18363 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 6500 574 2396 18368 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -17216084862849909054488+3110180292498940*WF+8748376699334000*n₀+4373844264580294*n₁-924546472870058*n₃
        else -17215973963934558181760+3110179245372350*WF+8748373753981898*n₀+4373842792020090*n₁-923719647773968*n₃
      else
        if upper=false then -34432169668312536402870+6220360574630290*WF+17496753369506098*n₀+8747688514580784*n₁-1849092942658614*n₃
        else -34431947870481834657414+6220358480377110*WF+17496747478801894*n₀+8747685569460376*n₁-1847439292466434*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_1998_359.1, local_1998_359.2, local_1999_359.1, local_1999_359.2, local_2000_359.1, local_2000_359.2, local_2000_360.1, local_2000_360.2, local_2697_359.1, local_2697_359.2, local_2700_360.1, local_2700_360.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,72,2102099772,668,1604,431448,729480389,2102183469,0,0⟩ else ⟨true,72,2077222852,676,1605,431447,729482075,4154613098,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 6500 20664 21940851947 12037354 q (300060844*q) (350000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5540540) (ncap : (three f).card≤21142)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤350000000000000000*q := by
  have wt : weight 6500 2396 (three f).card+574*(f.WF-(wY-1))≤21940851947 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 300000000*q+574*mixed q f.F≤300060844*q := by omega
  exact labels_of_surplus hq f 6500 574 2396 18368 (300000000*q) 21940851947 (300060844*q) 20971 (350000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

private theorem geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (hi : WF≤5540540)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤21142)
    (lead : n₃≤WF-5242874)
    (failed : margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃≤0) :
    WF-5242874+2*(n₀+n₁)<416044 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163 ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  rw [encoded q hq upper] at failed
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤297666 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤21142 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤275668+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<416044 ∧
      (t:ℤ)+((n₀:ℤ)+n₁)<524288 ∧
      3*(t:ℤ)+4*((n₀:ℤ)+n₁)<1048576 ∧
      7*(t:ℤ)+8*((n₀:ℤ)+n₁)<2097163 ∧
      5*(t:ℤ)+6*((n₀:ℤ)+n₁)<2097152 := by
    rcases hq with rfl|rfl <;> cases upper <;> norm_num at failed <;>
      refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [failed,width,t0,tHi,n3Hi,n3Lo,lead',shell',n0,n1]
  obtain ⟨a,b,c,d,e⟩ := rates
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,
    by exact_mod_cast d,by exact_mod_cast e⟩

private theorem det_and_fourth_arith (wf a0 a1 a2 a3 : ℕ)
    (lo : 5242874 ≤ wf) (deriv : 3 * (wf - 5242874) + 4 * (a0 + a1) < 1048576)
    (fourth : 7 * (wf - 5242874) + 8 * (a0 + a1) < 2097163)
    (part : 2097152 = a0 + a1 + a2 + a3) :
    3 * wf - 8 * 1048575 + 1 < 2 * (a2 * 2 + a3 * 5) ∧
      7 * wf + 2097152 + 8 < 8 * (a2 + a3) + 23 * 1048575 := by
  omega

/-- The paid alternative or the native determinant, fourth, plane, height,
ramification and derivative bounds for the low-gap shell. -/
theorem labels_or_geometry {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤21142) (lo : 5242874≤f.WF) (hi : f.WF≤5540540)
    (shell : f.WF≤5518542+2*(three f).card)
    (lead : (three f).card≤f.WF-5242874)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤350000000000000000*q ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF-5242874+2*(count f.k 0+count f.k 1)<416044) := by
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₂ := count f.k 2
  let n₃ := count f.k 3
  have h3 : (three f).card = n₃ := by
    unfold three n₃ count
    congr 1
  have geometric (upper : Bool)
      (fail : margin q ((if upper then 106 else 5)*q) f.WF n₀ n₁ n₃≤0) :
      B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF-5242874+2*(n₀+n₁)<416044 := by
    obtain ⟨plane,height,deriv,fourth,ram⟩ := geometry_of_endpoint q hq upper f.WF n₀ n₁ n₃
      lo hi (h3 ▸ shell) (h3 ▸ ncap) (h3 ▸ lead) fail
    have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,
      mul_one] at part
    have part' : 2097152 = n₀ + n₁ + n₂ + n₃ := by
      unfold n₀ n₁ n₂ n₃ count
      exact part
    have det := B6407GateOrdinary.determinant_sum f.k kcap
    obtain ⟨hdet, hfourth⟩ := det_and_fourth_arith f.WF n₀ n₁ n₂ n₃ lo deriv fourth part'
    have hplane1 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433774 := Nat.lt_trans plane (by decide)
    have hplane2 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433694 := Nat.lt_trans plane (by decide)
    refine ⟨⟨?_,?_,hplane1,hplane2,height,ram⟩,deriv,plane⟩
    · unfold B6407GateOrdinary.DeterminantGate
      rw [det]
      exact hdet
    · unfold B6407GateOrdinary.FourthGate
      exact hfourth
  by_cases a : 0<margin q (5*q) f.WF n₀ n₁ n₃
  · by_cases b : 0<margin q (106*q) f.WF n₀ n₁ n₃
    · exact Or.inl (pay hq f kcap hhi hi ncap
        (margin_affine q _ hlo hhi (by omega) _ _ _ _ a b) S P Az deg van many agree bad forced gap)
    · exact Or.inr (geometric true (le_of_not_gt b))
  · exact Or.inr (geometric false (le_of_not_gt a))

theorem strong_gates_or_payment_6410 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : B6407NativeLabelAssembly.ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (B6407NativeLabelAssembly.NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 20972)
    (z₀ : K) (rep : B6407NativeLabelAssembly.NativeAt f z₀ (P z₀) (Az z₀))
    (low : B6407NativeLabelAssembly.LowRepresentative rep) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 416044) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 106 * q := by
    have h40 := window.height
    omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 21142 := by rw [h3eq]; exact low.n3Cap
  have shell : f.WF ≤ 5518542 + 2 * (three f).card := by
    rw [h3eq, ← rep.weight]
    exact low.weightHi
  have lead : (three f).card ≤ f.WF - 5242874 := by
    rw [h3eq, ← rep.weight]
    have hsub : (Finset.univ.filter fun i : I => rep.D.k i = 3).image BinaryIRSProfile.domain ⊆
        (rep.D.gj 2).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hk3 : rep.D.k i = 3 := (Finset.mem_filter.mp hi).2
      have hex : B6407LabelFibre.exceptional f i :=
        B6407LabelFibre.order_three_exceptional f i (rep.orders ▸ hk3)
      have hf1z : rep.D.f1.map (Polynomial.evalRingHom (BinaryIRSProfile.domain i)) = 0 :=
        (rep.slopeFibre i).mpr hex
      have hg2z : (rep.D.gj 2).eval (BinaryIRSProfile.domain i) = 0 := by
        have h4 := congrArg (fun p : K[X] => p.coeff 4) hf1z
        rw [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom] at h4
        have hev : rep.D.f1.coeff 4 = rep.D.gj 2 := by simpa only [Fin.val_two] using rep.D.f1_coeff_even 2
        rwa [hev] at h4
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots rep.D.g2_ne_zero).mpr hg2z)
    have hcard : rep.D.n3 ≤ (rep.D.gj 2).natDegree := by
      have hn3 : rep.D.n3 = (Finset.univ.filter fun i : I => rep.D.k i = 3).card := by
        unfold B6407Table4Common.KerD45Data.n3
        apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := low.orderCap i; omega
      rw [hn3, ← Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective]
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hdeg := rep.D.natDegree_gj_le 2
    norm_num [wY] at hdeg
    omega
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₂ := count f.k 2
  let n₃ := count f.k 3
  have h3 : (three f).card = n₃ := by unfold three n₃ count; congr 1
  have geometric (upper : Bool)
      (fail : margin q ((if upper then 106 else 5)*q) f.WF n₀ n₁ n₃ ≤ 0) :
      B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF - 5242874 + 2*(n₀+n₁) < 416044 := by
    obtain ⟨plane,height,deriv,fourth,ram⟩ := geometry_of_endpoint q hq upper f.WF n₀ n₁ n₃
      window.lower window.weightCap (h3 ▸ shell) (h3 ▸ ncap) (h3 ▸ lead) fail
    have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
    have part' : 2097152 = n₀ + n₁ + n₂ + n₃ := by unfold n₀ n₁ n₂ n₃ count; exact part
    have det := B6407GateOrdinary.determinant_sum f.k kcap
    obtain ⟨hdet, hfourth⟩ := det_and_fourth_arith f.WF n₀ n₁ n₂ n₃ window.lower deriv fourth part'
    have hplane1 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433774 := Nat.lt_trans plane (by decide)
    have hplane2 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433694 := Nat.lt_trans plane (by decide)
    refine ⟨⟨?_,?_,hplane1,hplane2,height,ram⟩,deriv,plane⟩
    · unfold B6407GateOrdinary.DeterminantGate; rw [det]; exact hdet
    · unfold B6407GateOrdinary.FourthGate; exact hfourth
  by_cases a : 0 < margin q (5*q) f.WF n₀ n₁ n₃
  · by_cases b : 0 < margin q (106*q) f.WF n₀ n₁ n₃
    · left
      have pos := margin_affine q _ hlo hhi (by omega) _ _ _ _ a b
      have hw := window.weightCap
      have wt : weight 6500 2396 (three f).card + 574 * (f.WF - (wY - 1)) ≤ 21940851947 := by
        unfold weight; norm_num [wY]; omega
      have ht : 300000000*q + 574*mixed q f.F ≤ 300060844*q := by omega
      have paySmall := payment_of_surplus f 6500 574 2396 18368 (300000000*q) 21940851947 (300060844*q)
        20971 (350000000000000000*q) (witness q) (by decide) (by decide)
        (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap
        (surplus_of_margin hq f kcap hhi window.weightCap pos) wt ht (price q hq) S P Az
        (fun z hz => by obtain ⟨d⟩ := native z hz; exact d.message ▸ d.D.hPdeg)
        (fun z hz => by
          obtain ⟨d⟩ := native z hz
          rw [← d.message, ← d.contact]
          unfold B6407Table4Common.KerD45Data.F
          exact d.D.hFvan)
        (fun z hz => by
          obtain ⟨d⟩ := native z hz
          rw [← d.fitSet]
          exact d.D.hAz_card)
        (fun z hz i => by
          obtain ⟨d⟩ := native z hz
          rw [← d.fitSet, d.fullFits, d.message, d.received])
        (fun z hz i hi => by
          obtain ⟨d⟩ := native z hz
          rw [← d.fitSet]
          exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2))
        (fun z hz => by have := gap z hz; omega)
      obtain ⟨E, n, parts, cost, sub, cov, tickets, total⟩ := paySmall
      refine ⟨E, n, parts, cost, sub, cov, tickets, total.trans ?_⟩
      -- tight 5e18*q
      omega
    · exact Or.inr (geometric true (le_of_not_gt b))
  · exact Or.inr (geometric false (le_of_not_gt a))

end ProximityPrize.SubmissionBinaryLower.B6410SmallGate
