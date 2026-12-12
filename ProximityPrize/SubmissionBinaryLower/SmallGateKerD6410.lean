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
set_option maxHeartbeats 4000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem sourceSum256 : moments 1048575 440 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (256+d))=(95840, 37883140, 39723295154800, 16221177407881090) := by decide +kernel
private theorem sourceSum512 : moments 1048575 440 512=(128736, 43475460, 45587259302640, 17344126542192450) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (512+d))=(112768, 72115072, 75618036841600, 49003461003861760) := by decide +kernel
private theorem sourceSum768 : moments 1048575 440 768=(241504, 115590532, 121205296144240, 66347587546054210) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (768+d))=(112768, 100983680, 105888937475200, 95469252772847360) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 440 1024=(354272, 216574212, 227094233619440, 161816840318901570) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (1024+d))=(112768, 129852288, 136159838108800, 157433745666236160) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 440 1280=(467040, 346426500, 363254071728240, 319250585985137730) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (1280+d))=(112768, 158720896, 166430738742400, 234896939684028160) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 440 1536=(579808, 505147396, 529684810470640, 554147525669165890) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (1536+d))=(112768, 187589504, 196701639376000, 327858834826223360) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 440 1792=(692576, 692736900, 726386449846640, 882006360495389250) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (1792+d))=(112768, 216458112, 226972540009600, 436319431092821760) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 440 2048=(805344, 909195012, 953358989856240, 1318325791588211010) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (2048+d))=(112768, 245326720, 257243440643200, 560278728483823360) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 440 2304=(918112, 1154521732, 1210602430499440, 1878604520072034370) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (2304+d))=(112768, 274195328, 287514341276800, 699736726999228160) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 440 2560=(1030880, 1428717060, 1498116771776240, 2578341247071262530) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (2560+d))=(112768, 303063936, 317785241910400, 854693426639036160) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 440 2816=(1143648, 1731780996, 1815902013686640, 3433034673710298690) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (2816+d))=(112768, 331932544, 348056142544000, 1025148827403247360) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 440 3072=(1256416, 2063713540, 2163958156230640, 4458183501113546050) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (3072+d))=(112768, 360801152, 378327043177600, 1211102929291861760) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 440 3328=(1369184, 2424514692, 2542285199408240, 5669286430405407810) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (3328+d))=(112768, 389669760, 408597943811200, 1412555732304879360) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 440 3584=(1481952, 2814184452, 2950883143219440, 7081842162710287170) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (3584+d))=(112768, 418538368, 438868844444800, 1629507236442300160) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 440 3840=(1594720, 3232722820, 3389751987664240, 8711349399152587330) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (3840+d))=(112768, 447406976, 469139745078400, 1861957441704124160) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 440 4096=(1707488, 3680129796, 3858891732742640, 10573306840856711490) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (4096+d))=(112768, 476275584, 499410645712000, 2109906348090351360) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 440 4352=(1820256, 4156405380, 4358302378454640, 12683213188947062850) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (4352+d))=(112768, 505144192, 529681546345600, 2373353955600981760) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 440 4608=(1933024, 4661549572, 4887983924800240, 15056567144548044610) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (4608+d))=(112768, 534012800, 559952446979200, 2652300264236015360) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 440 4864=(2045792, 5195562372, 5447936371779440, 17708867408784059970) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (4864+d))=(112768, 562881408, 590223347612800, 2946745273995452160) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 440 5120=(2158560, 5758443780, 6038159719392240, 20655612682779512130) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (5120+d))=(112768, 591750016, 620494248246400, 3256688984879292160) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 440 5376=(2271328, 6350193796, 6658653967638640, 23912301667658804290) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (5376+d))=(112768, 620618624, 650765148880000, 3582131396887535360) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 440 5632=(2384096, 6970812420, 7309419116518640, 27494433064546339650) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (5632+d))=(112768, 649487232, 681036049513600, 3923072510020181760) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 440 5888=(2496864, 7620299652, 7990455166032240, 31417505574566521410) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (5888+d))=(112768, 678355840, 711306950147200, 4279512324277231360) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 440 6144=(2609632, 8298655492, 8701762116179440, 35697017898843752770) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (6144+d))=(112768, 707224448, 741577850780800, 4651450839658684160) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 440 6400=(2722400, 9005879940, 9443339966960240, 40348468738502436930) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (6400+d))=(112768, 736093056, 771848751414400, 5038888056164540160) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 440 6656=(2835168, 9741972996, 10215188718374640, 45387356794666977090) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (6656+d))=(112768, 764961664, 802119652048000, 5441823973794799360) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 440 6912=(2947936, 10506934660, 11017308370422640, 50829180768461776450) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (6912+d))=(112768, 793830272, 832390552681600, 5860258592549461760) := by decide +kernel
private theorem sourceSum7168 : moments 1048575 440 7168=(3060704, 11300764932, 11849698923104240, 56689439361011238210) := by
  rw [show 7168=6912+256 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (7168+d))=(112768, 822698880, 862661453315200, 6294191912428527360) := by decide +kernel
private theorem sourceSum7424 : moments 1048575 440 7424=(3173472, 12123463812, 12712360376419440, 62983631273439765570) := by
  rw [show 7424=7168+256 from rfl,moments_add,sourceSum7168,sourceChunk7168]
  decide +kernel
private theorem sourceChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (7424+d))=(112768, 851567488, 892932353948800, 6743623933431996160) := by decide +kernel
private theorem sourceSum7680 : moments 1048575 440 7680=(3286240, 12975031300, 13605292730368240, 69727255206871761730) := by
  rw [show 7680=7424+256 from rfl,moments_add,sourceSum7424,sourceChunk7424]
  decide +kernel
private theorem sourceChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (7680+d))=(112768, 880436096, 923203254582400, 7208554655559868160) := by decide +kernel
private theorem sourceSum7936 : moments 1048575 440 7936=(3399008, 13855467396, 14528495984950640, 76935809862431629890) := by
  rw [show 7936=7680+256 from rfl,moments_add,sourceSum7680,sourceChunk7680]
  decide +kernel
private theorem sourceChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (7936+d))=(112768, 909304704, 953474155216000, 7688984078812143360) := by decide +kernel
private theorem sourceSum8192 : moments 1048575 440 8192=(3511776, 14764772100, 15481970140166640, 84624793941243773250) := by
  rw [show 8192=7936+256 from rfl,moments_add,sourceSum7936,sourceChunk7936]
  decide +kernel
private theorem sourceChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (8192+d))=(112768, 938173312, 983745055849600, 8184912203188821760) := by decide +kernel
private theorem sourceSum8448 : moments 1048575 440 8448=(3624544, 15702945412, 16465715196016240, 92809706144432595010) := by
  rw [show 8448=8192+256 from rfl,moments_add,sourceSum8192,sourceChunk8192]
  decide +kernel
private theorem sourceChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (8448+d))=(112768, 967041920, 1014015956483200, 8696339028689903360) := by decide +kernel
private theorem sourceSum8704 : moments 1048575 440 8704=(3737312, 16669987332, 17479731152499440, 101506045173122498370) := by
  rw [show 8704=8448+256 from rfl,moments_add,sourceSum8448,sourceChunk8448]
  decide +kernel
private theorem sourceChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (8704+d))=(112768, 995910528, 1044286857116800, 9223264555315388160) := by decide +kernel
private theorem sourceSum8960 : moments 1048575 440 8960=(3850080, 17665897860, 18524018009616240, 110729309728437886530) := by
  rw [show 8960=8704+256 from rfl,moments_add,sourceSum8704,sourceChunk8704]
  decide +kernel
private theorem sourceChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (8960+d))=(112768, 1024779136, 1074557757750400, 9765688783065276160) := by decide +kernel
private theorem sourceSum9216 : moments 1048575 440 9216=(3962848, 18690676996, 19598575767366640, 120494998511503162690) := by
  rw [show 9216=8960+256 from rfl,moments_add,sourceSum8960,sourceChunk8960]
  decide +kernel
private theorem sourceChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (9216+d))=(112768, 1053647744, 1104828658384000, 10323611711939567360) := by decide +kernel
private theorem sourceSum9472 : moments 1048575 440 9472=(4075616, 19744324740, 20703404425750640, 130818610223442730050) := by
  rw [show 9472=9216+256 from rfl,moments_add,sourceSum9216,sourceChunk9216]
  decide +kernel
private theorem sourceChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (9472+d))=(112768, 1082516352, 1135099559017600, 10897033341938261760) := by decide +kernel
private theorem sourceSum9728 : moments 1048575 440 9728=(4188384, 20826841092, 21838503984768240, 141715643565380991810) := by
  rw [show 9728=9472+256 from rfl,moments_add,sourceSum9472,sourceChunk9472]
  decide +kernel
private theorem sourceChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (9728+d))=(112768, 1111384960, 1165370459651200, 11485953673061359360) := by decide +kernel
private theorem sourceSum9984 : moments 1048575 440 9984=(4301152, 21938226052, 23003874444419440, 153201597238442351170) := by
  rw [show 9984=9728+256 from rfl,moments_add,sourceSum9728,sourceChunk9728]
  decide +kernel
private theorem sourceChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (9984+d))=(112768, 1140253568, 1195641360284800, 12090372705308860160) := by decide +kernel
private theorem sourceSum10240 : moments 1048575 440 10240=(4413920, 23078479620, 24199515804704240, 165291969943751211330) := by
  rw [show 10240=9984+256 from rfl,moments_add,sourceSum9984,sourceChunk9984]
  decide +kernel
private theorem sourceChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (10240+d))=(112768, 1169122176, 1225912260918400, 12710290438680764160) := by decide +kernel
private theorem sourceSum10496 : moments 1048575 440 10496=(4526688, 24247601796, 25425428065622640, 178002260382431975490) := by
  rw [show 10496=10240+256 from rfl,moments_add,sourceSum10240,sourceChunk10240]
  decide +kernel
private theorem sourceChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (10496+d))=(112768, 1197990784, 1256183161552000, 13345706873177071360) := by decide +kernel
private theorem sourceSum10752 : moments 1048575 440 10752=(4639456, 25445592580, 26681611227174640, 191347967255609046850) := by
  rw [show 10752=10496+256 from rfl,moments_add,sourceSum10496,sourceChunk10496]
  decide +kernel
private theorem sourceChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (10752+d))=(112768, 1226859392, 1286454062185600, 13996622008797781760) := by decide +kernel
private theorem sourceSum11008 : moments 1048575 440 11008=(4752224, 26672451972, 27968065289360240, 205344589264406828610) := by
  rw [show 11008=10752+256 from rfl,moments_add,sourceSum10752,sourceChunk10752]
  decide +kernel
private theorem sourceChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (11008+d))=(112768, 1255728000, 1316724962819200, 14663035845542895360) := by decide +kernel
private theorem sourceSum11264 : moments 1048575 440 11264=(4864992, 27928179972, 29284790252179440, 220007625109949723970) := by
  rw [show 11264=11008+256 from rfl,moments_add,sourceSum11008,sourceChunk11008]
  decide +kernel
private theorem sourceChunk11264 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (11264+d))=(112768, 1284596608, 1346995863452800, 15344948383412412160) := by decide +kernel
private theorem sourceSum11520 : moments 1048575 440 11520=(4977760, 29212776580, 30631786115632240, 235352573493362136130) := by
  rw [show 11520=11264+256 from rfl,moments_add,sourceSum11264,sourceChunk11264]
  decide +kernel
private theorem sourceChunk11520 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (11520+d))=(112768, 1313465216, 1377266764086400, 16042359622406332160) := by decide +kernel
private theorem sourceSum11776 : moments 1048575 440 11776=(5090528, 30526241796, 32009052879718640, 251394933115768468290) := by
  rw [show 11776=11520+256 from rfl,moments_add,sourceSum11520,sourceChunk11520]
  decide +kernel
private theorem sourceChunk11776 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (11776+d))=(112768, 1342333824, 1407537664720000, 16755269562524655360) := by decide +kernel
private theorem sourceSum12032 : moments 1048575 440 12032=(5203296, 31868575620, 33416590544438640, 268150202678293123650) := by
  rw [show 12032=11776+256 from rfl,moments_add,sourceSum11776,sourceChunk11776]
  decide +kernel
private theorem sourceChunk12032 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (12032+d))=(112768, 1371202432, 1437808565353600, 17483678203767381760) := by decide +kernel
private theorem sourceSum12288 : moments 1048575 440 12288=(5316064, 33239778052, 34854399109792240, 285633880882060505410) := by
  rw [show 12288=12032+256 from rfl,moments_add,sourceSum12032,sourceChunk12032]
  decide +kernel
private theorem sourceChunk12288 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (12288+d))=(112768, 1400071040, 1468079465987200, 18227585546134511360) := by decide +kernel
private theorem sourceSum12544 : moments 1048575 440 12544=(5428832, 34639849092, 36322478575779440, 303861466428195016770) := by
  rw [show 12544=12288+256 from rfl,moments_add,sourceSum12288,sourceChunk12288]
  decide +kernel
private theorem sourceChunk12544 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (12544+d))=(112768, 1428939648, 1498350366620800, 18986991589626044160) := by decide +kernel
private theorem sourceSum12800 : moments 1048575 440 12800=(5541600, 36068788740, 37820828942400240, 322848458017821060930) := by
  rw [show 12800=12544+256 from rfl,moments_add,sourceSum12544,sourceChunk12544]
  decide +kernel
private theorem sourceChunk12800 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (12800+d))=(112768, 1457808256, 1528621267254400, 19761896334241980160) := by decide +kernel
private theorem sourceSum13056 : moments 1048575 440 13056=(5654368, 37526596996, 39349450209654640, 342610354352063041090) := by
  rw [show 13056=12800+256 from rfl,moments_add,sourceSum12800,sourceChunk12800]
  decide +kernel
private theorem sourceChunk13056 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (13056+d))=(112768, 1486676864, 1558892167888000, 20552299779982319360) := by decide +kernel
private theorem sourceSum13312 : moments 1048575 440 13312=(5767136, 39013273860, 40908342377542640, 363162654132045360450) := by
  rw [show 13312=13056+256 from rfl,moments_add,sourceSum13056,sourceChunk13056]
  decide +kernel
private theorem sourceChunk13312 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (13312+d))=(112768, 1515545472, 1589163068521600, 21358201926847061760) := by decide +kernel
private theorem sourceSum13568 : moments 1048575 440 13568=(5879904, 40528819332, 42497505446064240, 384520856058892422210) := by
  rw [show 13568=13312+256 from rfl,moments_add,sourceSum13312,sourceChunk13312]
  decide +kernel
private theorem sourceChunk13568 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (13568+d))=(112768, 1544414080, 1619433969155200, 22179602774836207360) := by decide +kernel
private theorem sourceSum13824 : moments 1048575 440 13824=(5992672, 42073233412, 44116939415219440, 406700458833728629570) := by
  rw [show 13824=13568+256 from rfl,moments_add,sourceSum13568,sourceChunk13568]
  decide +kernel
private theorem sourceChunk13824 : (∑ d∈Finset.range 256,momentsAt 1048575 440 (13824+d))=(112768, 1573282688, 1649704869788800, 23016502323949756160) := by decide +kernel
private theorem sourceSum14080 : moments 1048575 440 14080=(6105440, 43646516100, 45766644285008240, 429716961157678385730) := by
  rw [show 14080=13824+256 from rfl,moments_add,sourceSum13824,sourceChunk13824]
  decide +kernel
private theorem sourceChunk14080 : (∑ d∈Finset.range 50,momentsAt 1048575 440 (14080+d))=(22025, 310651600, 325741496630000, 4594425563853020500) := by decide +kernel
private theorem sourceSum14130 : moments 1048575 440 14130=(6127465, 43957167700, 46092385781638240, 434311386721531406230) := by
  rw [show 14130=14080+50 from rfl,moments_add,sourceSum14080,sourceChunk14080]
  decide +kernel

private theorem sourceMoments : moments 1048575 440 14130=(6127465, 43957167700, 46092385781638240, 434311386721531406230) := sourceSum14130
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 439 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (256+d))=(95768, 37848940, 39687433921444, 16204110732325990) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 439 512=(128664, 43441260, 45551398069284, 17327059866637350) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (512+d))=(112512, 71951488, 75446506861312, 48892387421830528) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 439 768=(241176, 115392748, 120997904930596, 66219447288467878) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (768+d))=(112512, 100754560, 105648688083712, 95252763642838400) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 439 1024=(353688, 216147308, 226646593014308, 161472210931306278) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (1024+d))=(112512, 129557632, 135850869306112, 157076656649715072) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 439 1280=(466200, 345704940, 362497462320420, 318548867581021350) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (1280+d))=(112512, 158360704, 166053050528512, 234364066442460544) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 439 1536=(578712, 504065644, 528550512848932, 552912934023481894) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (1536+d))=(112512, 187163776, 196255231750912, 327114993021074816) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 439 1792=(691224, 691229420, 724805744599844, 880027927044556710) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (1792+d))=(112512, 215966848, 226457412973312, 435329436385557888) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 439 2048=(803736, 907196268, 951263157573156, 1315357363430114598) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (2048+d))=(112512, 244769920, 256659594195712, 559007396535909760) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 439 2304=(916248, 1151966188, 1207922751768868, 1874364759966024358) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (2304+d))=(112512, 273572992, 286861775418112, 698148873472130432) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 439 2560=(1028760, 1425539180, 1494784527186980, 2572513633438154790) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (2560+d))=(112512, 302376064, 317063956640512, 852753867194219904) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 439 2816=(1141272, 1727915244, 1811848483827492, 3425267500632374694) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (2816+d))=(112512, 331179136, 347266137862912, 1022822377702178176) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 439 3072=(1253784, 2059094380, 2159114621690404, 4448089878334552870) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (3072+d))=(112512, 359982208, 377468319085312, 1208354404996005248) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 439 3328=(1366296, 2419076588, 2536582940775716, 5656444283330558118) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (3328+d))=(112512, 388785280, 407670500307712, 1409349949075701120) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 439 3584=(1478808, 2807861868, 2944253441083428, 7065794232406259238) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (3584+d))=(112512, 417588352, 437872681530112, 1625809009941265792) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 439 3840=(1591320, 3225450220, 3382126122613540, 8691603242347525030) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (3840+d))=(112512, 446391424, 468074862752512, 1857731587592699264) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 439 4096=(1703832, 3671841644, 3850200985366052, 10549334829940224294) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (4096+d))=(112512, 475194496, 498277043974912, 2105117682030001536) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 439 4352=(1816344, 4147036140, 4348478029340964, 12654452511970225830) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (4352+d))=(112512, 503997568, 528479225197312, 2367967293253172608) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 439 4608=(1928856, 4651033708, 4876957254538276, 15022419805223398438) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (4608+d))=(112512, 532800640, 558681406419712, 2646280421262212480) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 439 4864=(2041368, 5183834348, 5435638660957988, 17668700226485610918) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (4864+d))=(112512, 561603712, 588883587642112, 2940057066057121152) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 439 5120=(2153880, 5745438060, 6024522248600100, 20608757292542732070) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (5120+d))=(112512, 590406784, 619085768864512, 3249297227637898624) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 439 5376=(2266392, 6335844844, 6643608017464612, 23858054520180630694) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (5376+d))=(112512, 619209856, 649287950086912, 3574000906004544896) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 439 5632=(2378904, 6955054700, 7292895967551524, 27432055426185175590) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (5632+d))=(112512, 648012928, 679490131309312, 3914168101157059968) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 439 5888=(2491416, 7603067628, 7972386098860836, 31346223527342235558) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (5888+d))=(112512, 676816000, 709692312531712, 4269798813095443840) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 439 6144=(2603928, 8279883628, 8682078411392548, 35616022340437679398) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (6144+d))=(112512, 705619072, 739894493754112, 4640893041819696512) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 439 6400=(2716440, 8985502700, 9421972905146660, 40256915382257375910) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (6400+d))=(112512, 734422144, 770096674976512, 5027450787329817984) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 439 6656=(2828952, 9719924844, 10192069580123172, 45284366169587193894) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (6656+d))=(112512, 763225216, 800298856198912, 5429472049625808256) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 439 6912=(2941464, 10483150060, 10992368436322084, 50713838219213002150) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (6912+d))=(112512, 792028288, 830501037421312, 5846956828707667328) := by decide +kernel
private theorem cofactorSum7168 : moments 1048575 439 7168=(3053976, 11275178348, 11822869473743396, 56560795047920669478) := by
  rw [show 7168=6912+256 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (7168+d))=(112512, 820831360, 860703218643712, 6279905124575395200) := by decide +kernel
private theorem cofactorSum7424 : moments 1048575 439 7424=(3166488, 12096009708, 12683572692387108, 62840700172496064678) := by
  rw [show 7424=7168+256 from rfl,moments_add,cofactorSum7168,cofactorChunk7168]
  decide +kernel
private theorem cofactorChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (7424+d))=(112512, 849634432, 890905399866112, 6728316937228991872) := by decide +kernel
private theorem cofactorSum7680 : moments 1048575 439 7680=(3279000, 12945644140, 13574478092253220, 69569017109725056550) := by
  rw [show 7680=7424+256 from rfl,moments_add,cofactorSum7424,cofactorChunk7424]
  decide +kernel
private theorem cofactorChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (7680+d))=(112512, 878437504, 921107581088512, 7192192266668457344) := by decide +kernel
private theorem cofactorSum7936 : moments 1048575 439 7936=(3391512, 13824081644, 14495585673341732, 76761209376393513894) := by
  rw [show 7936=7680+256 from rfl,moments_add,cofactorSum7680,cofactorChunk7680]
  decide +kernel
private theorem cofactorChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (7936+d))=(112512, 907240576, 951309762310912, 7671531112893791616) := by decide +kernel
private theorem cofactorSum8192 : moments 1048575 439 8192=(3504024, 14731322220, 15446895435652644, 84432740489287305510) := by
  rw [show 8192=7936+256 from rfl,moments_add,cofactorSum7936,cofactorChunk7936]
  decide +kernel
private theorem cofactorChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (8192+d))=(112512, 936043648, 981511943533312, 8166333475904994688) := by decide +kernel
private theorem cofactorSum8448 : moments 1048575 439 8448=(3616536, 15667365868, 16428407379185956, 92599073965192300198) := by
  rw [show 8448=8192+256 from rfl,moments_add,cofactorSum8192,cofactorChunk8192]
  decide +kernel
private theorem cofactorChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (8448+d))=(112512, 964846720, 1011714124755712, 8676599355702066560) := by decide +kernel
private theorem cofactorSum8704 : moments 1048575 439 8704=(3729048, 16632212588, 17440121503941668, 101275673320894366758) := by
  rw [show 8704=8448+256 from rfl,moments_add,cofactorSum8448,cofactorChunk8448]
  decide +kernel
private theorem cofactorChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (8704+d))=(112512, 993649792, 1041916305978112, 9202328752285007232) := by decide +kernel
private theorem cofactorSum8960 : moments 1048575 439 8960=(3841560, 17625862380, 18482037809919780, 110478002073179373990) := by
  rw [show 8960=8704+256 from rfl,moments_add,cofactorSum8704,cofactorChunk8704]
  decide +kernel
private theorem cofactorChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (8960+d))=(112512, 1022452864, 1072118487200512, 9743521665653816704) := by decide +kernel
private theorem cofactorSum9216 : moments 1048575 439 9216=(3954072, 18648315244, 19554156297120292, 120221523738833190694) := by
  rw [show 9216=8960+256 from rfl,moments_add,cofactorSum8960,cofactorChunk8960]
  decide +kernel
private theorem cofactorChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (9216+d))=(112512, 1051255936, 1102320668422912, 10300178095808494976) := by decide +kernel
private theorem cofactorSum9472 : moments 1048575 439 9472=(4066584, 19699571180, 20656476965543204, 130521701834641685670) := by
  rw [show 9472=9216+256 from rfl,moments_add,cofactorSum9216,cofactorChunk9216]
  decide +kernel
private theorem cofactorChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (9472+d))=(112512, 1080059008, 1132522849645312, 10872298042749042048) := by decide +kernel
private theorem cofactorSum9728 : moments 1048575 439 9728=(4179096, 20779630188, 21788999815188516, 141393999877390727718) := by
  rw [show 9728=9472+256 from rfl,moments_add,cofactorSum9472,cofactorChunk9472]
  decide +kernel
private theorem cofactorChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (9728+d))=(112512, 1108862080, 1162725030867712, 11459881506475457920) := by decide +kernel
private theorem cofactorSum9984 : moments 1048575 439 9984=(4291608, 21888492268, 22951724846056228, 152853881383866185638) := by
  rw [show 9984=9728+256 from rfl,moments_add,cofactorSum9728,cofactorChunk9728]
  decide +kernel
private theorem cofactorChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (9984+d))=(112512, 1137665152, 1192927212090112, 12062928486987742592) := by decide +kernel
private theorem cofactorSum10240 : moments 1048575 439 10240=(4404120, 23026157420, 24144652058146340, 164916809870853928230) := by
  rw [show 10240=9984+256 from rfl,moments_add,cofactorSum9984,cofactorChunk9984]
  decide +kernel
private theorem cofactorChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (10240+d))=(112512, 1166468224, 1223129393312512, 12681438984285896064) := by decide +kernel
private theorem cofactorSum10496 : moments 1048575 439 10496=(4516632, 24192625644, 25367781451458852, 177598248855139824294) := by
  rw [show 10496=10240+256 from rfl,moments_add,cofactorSum10240,cofactorChunk10240]
  decide +kernel
private theorem cofactorChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (10496+d))=(112512, 1195271296, 1253331574534912, 13315412998369918336) := by decide +kernel
private theorem cofactorSum10752 : moments 1048575 439 10752=(4629144, 25387896940, 26621113025993764, 190913661853509742630) := by
  rw [show 10752=10496+256 from rfl,moments_add,cofactorSum10496,cofactorChunk10496]
  decide +kernel
private theorem cofactorChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (10752+d))=(112512, 1224074368, 1283533755757312, 13964850529239809408) := by decide +kernel
private theorem cofactorSum11008 : moments 1048575 439 11008=(4741656, 26611971308, 27904646781751076, 204878512382749552038) := by
  rw [show 11008=10752+256 from rfl,moments_add,cofactorSum10752,cofactorChunk10752]
  decide +kernel
private theorem cofactorChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (11008+d))=(112512, 1252877440, 1313735936979712, 14629751576895569280) := by decide +kernel
private theorem cofactorSum11264 : moments 1048575 439 11264=(4854168, 27864848748, 29218382718730788, 219508263959645121318) := by
  rw [show 11264=11008+256 from rfl,moments_add,cofactorSum11008,cofactorChunk11008]
  decide +kernel
private theorem cofactorChunk11264 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (11264+d))=(112512, 1281680512, 1343938118202112, 15310116141337197952) := by decide +kernel
private theorem cofactorSum11520 : moments 1048575 439 11520=(4966680, 29146529260, 30562320836932900, 234818380100982319270) := by
  rw [show 11520=11264+256 from rfl,moments_add,cofactorSum11264,cofactorChunk11264]
  decide +kernel
private theorem cofactorChunk11520 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (11520+d))=(112512, 1310483584, 1374140299424512, 16005944222564695424) := by decide +kernel
private theorem cofactorSum11776 : moments 1048575 439 11776=(5079192, 30457012844, 31936461136357412, 250824324323547014694) := by
  rw [show 11776=11520+256 from rfl,moments_add,cofactorSum11520,cofactorChunk11520]
  decide +kernel
private theorem cofactorChunk11776 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (11776+d))=(112512, 1339286656, 1404342480646912, 16717235820578061696) := by decide +kernel
private theorem cofactorSum12032 : moments 1048575 439 12032=(5191704, 31796299500, 33340803617004324, 267541560144125076390) := by
  rw [show 12032=11776+256 from rfl,moments_add,cofactorSum11776,cofactorChunk11776]
  decide +kernel
private theorem cofactorChunk12032 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (12032+d))=(112512, 1368089728, 1434544661869312, 17443990935377296768) := by decide +kernel
private theorem cofactorSum12288 : moments 1048575 439 12288=(5304216, 33164389228, 34775348278873636, 284985551079502373158) := by
  rw [show 12288=12032+256 from rfl,moments_add,cofactorSum12032,cofactorChunk12032]
  decide +kernel
private theorem cofactorChunk12288 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (12288+d))=(112512, 1396892800, 1464746843091712, 18186209566962400640) := by decide +kernel
private theorem cofactorSum12544 : moments 1048575 439 12544=(5416728, 34561282028, 36240095121965348, 303171760646464773798) := by
  rw [show 12544=12288+256 from rfl,moments_add,cofactorSum12288,cofactorChunk12288]
  decide +kernel
private theorem cofactorChunk12544 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (12544+d))=(112512, 1425695872, 1494949024314112, 18943891715333373312) := by decide +kernel
private theorem cofactorSum12800 : moments 1048575 439 12800=(5529240, 35986977900, 37735044146279460, 322115652361798147110) := by
  rw [show 12800=12544+256 from rfl,moments_add,cofactorSum12544,cofactorChunk12544]
  decide +kernel
private theorem cofactorChunk12800 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (12800+d))=(112512, 1454498944, 1525151205536512, 19717037380490214784) := by decide +kernel
private theorem cofactorSum13056 : moments 1048575 439 13056=(5641752, 37441476844, 39260195351815972, 341832689742288361894) := by
  rw [show 13056=12800+256 from rfl,moments_add,cofactorSum12800,cofactorChunk12800]
  decide +kernel
private theorem cofactorChunk13056 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (13056+d))=(112512, 1483302016, 1555353386758912, 20505646562432925056) := by decide +kernel
private theorem cofactorSum13312 : moments 1048575 439 13312=(5754264, 38924778860, 40815548738574884, 362338336304721286950) := by
  rw [show 13312=13056+256 from rfl,moments_add,cofactorSum13056,cofactorChunk13056]
  decide +kernel
private theorem cofactorChunk13312 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (13312+d))=(112512, 1512105088, 1585555567981312, 21309719261161504128) := by decide +kernel
private theorem cofactorSum13568 : moments 1048575 439 13568=(5866776, 40436883948, 42401104306556196, 383648055565882791078) := by
  rw [show 13568=13312+256 from rfl,moments_add,cofactorSum13312,cofactorChunk13312]
  decide +kernel
private theorem cofactorChunk13568 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (13568+d))=(112512, 1540908160, 1615757749203712, 22129255476675952000) := by decide +kernel
private theorem cofactorSum13824 : moments 1048575 439 13824=(5979288, 41977792108, 44016862055759908, 405777311042558743078) := by
  rw [show 13824=13568+256 from rfl,moments_add,cofactorSum13568,cofactorChunk13568]
  decide +kernel
private theorem cofactorChunk13824 : (∑ d∈Finset.range 256,momentsAt 1048575 439 (13824+d))=(112512, 1569711232, 1645959930426112, 22964255208976268672) := by decide +kernel
private theorem cofactorSum14080 : moments 1048575 439 14080=(6091800, 43547503340, 45662821986186020, 428741566251535011750) := by
  rw [show 14080=13824+256 from rfl,moments_add,cofactorSum13824,cofactorChunk13824]
  decide +kernel
private theorem cofactorChunk14080 : (∑ d∈Finset.range 45,momentsAt 1048575 439 (14080+d))=(19777, 278895254, 292442586627047, 4124028854191055194) := by decide +kernel
private theorem cofactorSum14125 : moments 1048575 439 14125=(6111577, 43826398594, 45955264572813067, 432865595105726066944) := by
  rw [show 14125=14080+45 from rfl,moments_add,cofactorSum14080,cofactorChunk14080]
  decide +kernel

private theorem cofactorMoments : moments 1048575 439 14125=(6111577, 43826398594, 45955264572813067, 432865595105726066944) := cofactorSum14125
private theorem local_4998_439 : rankKerD 4998 439=10512302219 ∧ localMoment 4998 439=36583089319372 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_4999_439 : rankKerD 4999 439=10516599760 ∧ localMoment 4999 439=36605051232710 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_5000_439 : rankKerD 5000 439=10520898180 ∧ localMoment 5000 439=36627021934290 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_5000_440 : rankKerD 5000 440=10543799760 ∧ localMoment 5000 440=36710371564970 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_6797_439 : rankKerD 6797 439=19665186057 ∧ localMoment 6797 439=92008889868918 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_6800_440 : rankKerD 6800 440=19726176660 ∧ localMoment 6800 440=92340409672370 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((200000000*(q:ℤ)+1)*6127465-q*43957167700)-
    ((200000000*(q:ℤ)+1)*46092385781638240-q*434311386721531406230)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((200000000*(q:ℤ)-H+1)*6111577-q*43826398594)-
    ((200000000*(q:ℤ)-H+1)*45955264572813067-q*432865595105726066944)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 14816269999+3600*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 5000 440 1800 q (200000000*q) H n₀ n₁ n₃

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
    let W := weight 5000 1800 c3
    let T := 200000000 * q
    H ≤ T ∧ q * (440 + 2 * (5000 + 1800)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 14129 ≤ W ∧ wY * (14129 - 5) ≤ W - wf ∧
      q * 14129 ≤ T + 1 ∧ q * (14129 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 14816269999 + 3600 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (5000 * 1481627 + 1800 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5540540)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 5000 440 1800 14129 (200000000*q) := by
  let W := weight 5000 1800 (three f).card
  let H := mixed q f.F
  let T := 200000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := small_gate_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=14816269999+3600*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 440 q T 14129 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 439 q (T-H) 14124 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 440 q T 14129 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 440 q (200000000*q) 14129 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 439 q (T-H) 14124 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 439 q (200000000*q - H) 14124 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 5000 440 1800 14129 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -6766071250168337951872+1222271549155098*WF+3438296466002476*n₀+1718972441792996*n₁-357908615907596*n₃
        else -6766020374534720430538+1222270931885821*WF+3438294729618354*n₀+1718971573689714*n₁-357535329045672*n₃
      else
        if upper=false then -13532142466506096520530+2444543092198619*WF+6876592914813030*n₀+3437944874990910*n₁-715817230025868*n₃
        else -13532040715238861477862+2444541857660065*WF+6876589442044786*n₀+3437943138784346*n₁-715070656302020*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_4998_439.1, local_4998_439.2, local_4999_439.1, local_4999_439.2, local_5000_439.1, local_5000_439.2, local_5000_440.1, local_5000_440.2, local_6797_439.1, local_6797_439.2, local_6800_440.1, local_6800_440.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,56,2159194145,500,2011,431041,566101988,2652722555,0,0⟩ else ⟨true,56,2159194145,500,2011,431041,566101988,4318516988,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 5000 15889 16868795839 9227240 q (200046640*q) (350000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5540540) (ncap : (three f).card≤21128)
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
  have wt : weight 5000 1800 (three f).card+440*(f.WF-(wY-1))≤16868795839 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 200000000*q+440*mixed q f.F≤200046640*q := by omega
  exact labels_of_surplus hq f 5000 440 1800 14129 (200000000*q) 16868795839 (200046640*q) 20971 (350000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

private theorem geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (hi : WF≤5540540)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤21128)
    (lead : n₃≤WF-5242874)
    (failed : margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃≤0) :
    WF-5242874+2*(n₀+n₁)<416360 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163 ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  rw [encoded q hq upper] at failed
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤297666 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤21128 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤275668+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<416360 ∧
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
    (ncap : (three f).card≤21128) (lo : 5242874≤f.WF) (hi : f.WF≤5540540)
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
        f.WF-5242874+2*(count f.k 0+count f.k 1)<416360) := by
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
        f.WF-5242874+2*(n₀+n₁)<416360 := by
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
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 416360) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 106 * q := by
    have h40 := window.height
    omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 21128 := by rw [h3eq]; exact low.n3Cap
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
        f.WF - 5242874 + 2*(n₀+n₁) < 416360 := by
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
      have wt : weight 5000 1800 (three f).card + 440 * (f.WF - (wY - 1)) ≤ 16868795839 := by
        unfold weight; norm_num [wY]; omega
      have ht : 200000000*q + 440*mixed q f.F ≤ 200046640*q := by omega
      have paySmall := payment_of_surplus f 5000 440 1800 14129 (200000000*q) 16868795839 (200046640*q)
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
