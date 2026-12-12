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

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1481546+b*n₃)-1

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
    (many : ∀ z∈S,1481546≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481546 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481546)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481546+b*t3) := by
      have h1 : 1 ≤ m * 1481546 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481546 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481546 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481546 + b * t3) - 1 : ℕ) : ℤ) = _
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
    (many : ∀ z∈S,1481546≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481546 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481546)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481546+b*t3) := by
      have h1 : 1 ≤ m * 1481546 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481546 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481546 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481546 + b * t3) - 1 : ℕ) : ℤ) = _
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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem sourceSum256 : moments 1048575 310 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (256+d))=(78030, 30084830, 31546188742195, 12598876825166315) := by decide +kernel
private theorem sourceSum512 : moments 1048575 310 512=(110926, 35677150, 37410152890035, 13721825959477675) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (512+d))=(79488, 50832512, 53301688969600, 34541577614029440) := by decide +kernel
private theorem sourceSum768 : moments 1048575 310 768=(190414, 86509662, 90711841859635, 48263403573507115) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (768+d))=(79488, 71181440, 74639066147200, 67294414072935040) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 310 1024=(269902, 157691102, 165350908006835, 115557817646442155) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (1024+d))=(79488, 91530368, 95976443324800, 110971987646771840) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 310 1280=(349390, 249221470, 261327351331635, 226529805293213995) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (1280+d))=(79488, 111879296, 117313820502400, 165574298335539840) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 310 1536=(428878, 361100766, 378641171834035, 392104103628753835) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (1536+d))=(79488, 132228224, 138651197680000, 231101346139239040) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 310 1792=(508366, 493328990, 517292369514035, 623205449767992875) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (1792+d))=(79488, 152577152, 159988574857600, 307553131057869440) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 310 2048=(587854, 645906142, 677280944371635, 930758580825862315) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (2048+d))=(79488, 172926080, 181325952035200, 394929653091431040) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 310 2304=(667342, 818832222, 858606896406835, 1325688233917293355) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (2304+d))=(79488, 193275008, 202663329212800, 493230912239923840) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 310 2560=(746830, 1012107230, 1061270225619635, 1818919146157217195) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (2560+d))=(79488, 213623936, 224000706390400, 602456908503347840) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 310 2816=(826318, 1225731166, 1285270932010035, 2421376054660565035) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (2816+d))=(79488, 233972864, 245338083568000, 722607641881703040) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 310 3072=(905806, 1459704030, 1530609015578035, 3143983696542268075) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (3072+d))=(79488, 254321792, 266675460745600, 853683112374989440) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 310 3328=(985294, 1714025822, 1797284476323635, 3997666808917257515) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (3328+d))=(79488, 274670720, 288012837923200, 995683319983207040) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 310 3584=(1064782, 1988696542, 2085297314246835, 4993350128900464555) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (3584+d))=(79488, 295019648, 309350215100800, 1148608264706355840) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 310 3840=(1144270, 2283716190, 2394647529347635, 6141958393606820395) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (3840+d))=(79488, 315368576, 330687592278400, 1312457946544435840) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 310 4096=(1223758, 2599084766, 2725335121626035, 7454416340151256235) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (4096+d))=(79488, 335717504, 352024969456000, 1487232365497447040) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 310 4352=(1303246, 2934802270, 3077360091082035, 8941648705648703275) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (4352+d))=(79488, 356066432, 373362346633600, 1672931521565389440) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 310 4608=(1382734, 3290868702, 3450722437715635, 10614580227214092715) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (4608+d))=(79488, 376415360, 394699723811200, 1869555414748263040) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 310 4864=(1462222, 3667284062, 3845422161526835, 12484135641962355755) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (4864+d))=(79488, 396764288, 416037100988800, 2077104045046067840) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 310 5120=(1541710, 4064048350, 4261459262515635, 14561239687008423595) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (5120+d))=(79488, 417113216, 437374478166400, 2295577412458803840) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 310 5376=(1621198, 4481161566, 4698833740682035, 16856817099467227435) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (5376+d))=(79488, 437462144, 458711855344000, 2524975516986471040) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 310 5632=(1700686, 4918623710, 5157545596026035, 19381792616453698475) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (5632+d))=(79488, 457811072, 480049232521600, 2765298358629069440) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 310 5888=(1780174, 5376434782, 5637594828547635, 22147090975082767915) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (5888+d))=(79488, 478160000, 501386609699200, 3016545937386599040) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 310 6144=(1859662, 5854594782, 6138981438246835, 25163636912469366955) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (6144+d))=(79488, 498508928, 522723986876800, 3278718253259059840) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 310 6400=(1939150, 6353103710, 6661705425123635, 28442355165728426795) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (6400+d))=(79488, 518857856, 544061364054400, 3551815306246451840) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 310 6656=(2018638, 6871961566, 7205766789178035, 31994170471974878635) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (6656+d))=(79488, 539206784, 565398741232000, 3835837096348775040) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 310 6912=(2098126, 7411168350, 7771165530410035, 35830007568323653675) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (6912+d))=(79488, 559555712, 586736118409600, 4130783623566029440) := by decide +kernel
private theorem sourceSum7168 : moments 1048575 310 7168=(2177614, 7970724062, 8357901648819635, 39960791191889683115) := by
  rw [show 7168=6912+256 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (7168+d))=(79488, 579904640, 608073495587200, 4436654887898215040) := by decide +kernel
private theorem sourceSum7424 : moments 1048575 310 7424=(2257102, 8550628702, 8965975144406835, 44397446079787898155) := by
  rw [show 7424=7168+256 from rfl,moments_add,sourceSum7168,sourceChunk7168]
  decide +kernel
private theorem sourceChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (7424+d))=(79488, 600253568, 629410872764800, 4753450889345331840) := by decide +kernel
private theorem sourceSum7680 : moments 1048575 310 7680=(2336590, 9150882270, 9595386017171635, 49150896969133229995) := by
  rw [show 7680=7424+256 from rfl,moments_add,sourceSum7424,sourceChunk7424]
  decide +kernel
private theorem sourceChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (7680+d))=(79488, 620602496, 650748249942400, 5081171627907379840) := by decide +kernel
private theorem sourceSum7936 : moments 1048575 310 7936=(2416078, 9771484766, 10246134267114035, 54232068597040609835) := by
  rw [show 7936=7680+256 from rfl,moments_add,sourceSum7680,sourceChunk7680]
  decide +kernel
private theorem sourceChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (7936+d))=(79488, 640951424, 672085627120000, 5419817103584359040) := by decide +kernel
private theorem sourceSum8192 : moments 1048575 310 8192=(2495566, 10412436190, 10918219894234035, 59651885700624968875) := by
  rw [show 8192=7936+256 from rfl,moments_add,sourceSum7936,sourceChunk7936]
  decide +kernel
private theorem sourceChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (8192+d))=(79488, 661300352, 693423004297600, 5769387316376269440) := by decide +kernel
private theorem sourceSum8448 : moments 1048575 310 8448=(2575054, 11073736542, 11611642898531635, 65421273017001238315) := by
  rw [show 8448=8192+256 from rfl,moments_add,sourceSum8192,sourceChunk8192]
  decide +kernel
private theorem sourceChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (8448+d))=(79488, 681649280, 714760381475200, 6129882266283111040) := by decide +kernel
private theorem sourceSum8704 : moments 1048575 310 8704=(2654542, 11755385822, 12326403280006835, 71551155283284349355) := by
  rw [show 8704=8448+256 from rfl,moments_add,sourceSum8448,sourceChunk8448]
  decide +kernel
private theorem sourceChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (8704+d))=(79488, 701998208, 736097758652800, 6501301953304883840) := by decide +kernel
private theorem sourceSum8960 : moments 1048575 310 8960=(2734030, 12457384030, 13062501038659635, 78052457236589233195) := by
  rw [show 8960=8704+256 from rfl,moments_add,sourceSum8704,sourceChunk8704]
  decide +kernel
private theorem sourceChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (8960+d))=(79488, 722347136, 757435135830400, 6883646377441587840) := by decide +kernel
private theorem sourceSum9216 : moments 1048575 310 9216=(2813518, 13179731166, 13819936174490035, 84936103614030821035) := by
  rw [show 9216=8960+256 from rfl,moments_add,sourceSum8960,sourceChunk8960]
  decide +kernel
private theorem sourceChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (9216+d))=(79488, 742696064, 778772513008000, 7276915538693223040) := by decide +kernel
private theorem sourceSum9472 : moments 1048575 310 9472=(2893006, 13922427230, 14598708687498035, 92213019152724044075) := by
  rw [show 9472=9216+256 from rfl,moments_add,sourceSum9216,sourceChunk9216]
  decide +kernel
private theorem sourceChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 310 (9472+d))=(79488, 763044992, 800109890185600, 7681109437059789440) := by decide +kernel
private theorem sourceSum9728 : moments 1048575 310 9728=(2972494, 14685472222, 15398818577683635, 99894128589783833515) := by
  rw [show 9728=9472+256 from rfl,moments_add,sourceSum9472,sourceChunk9472]
  decide +kernel
private theorem sourceChunk9728 : (∑ d∈Finset.range 163,momentsAt 1048575 310 (9728+d))=(50612, 496453108, 520568309888795, 5106372052058805805) := by decide +kernel
private theorem sourceSum9891 : moments 1048575 310 9891=(3023106, 15181925330, 15919386887572430, 105000500641842639320) := by
  rw [show 9891=9728+163 from rfl,moments_add,sourceSum9728,sourceChunk9728]
  decide +kernel
private theorem sourceMoments : moments 1048575 310 9891=(3023106, 15181925330, 15919386887572430, 105000500641842639320) := sourceSum9891
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 309 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (256+d))=(77828, 30002010, 31459345823214, 12562551067074105) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 309 512=(110724, 35594330, 37323309971054, 13685500201385465) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (512+d))=(79232, 50668928, 53130158956032, 34430504010732288) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 309 768=(189956, 86263258, 90453468927086, 48116004212117753) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (768+d))=(79232, 70952320, 74398816722432, 67077924913140480) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 309 1024=(269188, 157215578, 164852285649518, 115193929125258233) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (1024+d))=(79232, 91235712, 95667474488832, 110614898591945472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 309 1280=(348420, 248451290, 260519760138350, 225808827717203705) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (1280+d))=(79232, 111519104, 116936132255232, 165041425047147264) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 309 1536=(427652, 359970394, 377455892393582, 390850252764350969) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (1536+d))=(79232, 131802496, 138204790021632, 230357504278745856) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 309 1792=(506884, 491772890, 515660682415214, 621207757043096825) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (1792+d))=(79232, 152085888, 159473447788032, 306563136286741248) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 309 2048=(586116, 643858778, 675134130203246, 927770893329838073) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (2048+d))=(79232, 172369280, 180742105554432, 393658321071133440) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 309 2304=(665348, 816228058, 855876235757678, 1321429214400971513) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (2304+d))=(79232, 192652672, 202010763320832, 491643058631922432) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 309 2560=(744580, 1008880730, 1057886999078510, 1813072273032893945) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (2560+d))=(79232, 212936064, 223279421087232, 600517348969108224) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 309 2816=(823812, 1221816794, 1281166420165742, 2413589622002002169) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (2816+d))=(79232, 233219456, 244548078853632, 720281192082690816) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 309 3072=(903044, 1455036250, 1525714499019374, 3133870814084692985) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (3072+d))=(79232, 253502848, 265816736620032, 850934587972670208) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 309 3328=(982276, 1708539098, 1791531235639406, 3984805402057363193) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (3328+d))=(79232, 273786240, 287085394386432, 992477536639046400) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 309 3584=(1061508, 1982325338, 2078616630025838, 4977282938696409593) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (3584+d))=(79232, 294069632, 308354052152832, 1144910038081819392) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 309 3840=(1140740, 2276394970, 2386970682178670, 6122192976778228985) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (3840+d))=(79232, 314353024, 329622709919232, 1308232092300989184) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 309 4096=(1219972, 2590747994, 2716593392097902, 7430425069079218169) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (4096+d))=(79232, 334636416, 350891367685632, 1482443699296555776) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 309 4352=(1299204, 2925384410, 3067484759783534, 8912868768375773945) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (4352+d))=(79232, 354919808, 372160025452032, 1667544859068519168) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 309 4608=(1378436, 3280304218, 3439644785235566, 10580413627444293113) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (4608+d))=(79232, 375203200, 393428683218432, 1863535571616879360) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 309 4864=(1457668, 3655507418, 3833073468453998, 12443949199061172473) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (4864+d))=(79232, 395486592, 414697340984832, 2070415836941636352) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 309 5120=(1536900, 4050994010, 4247770809438830, 14514365036002808825) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (5120+d))=(79232, 415769984, 435965998751232, 2288185655042790144) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 309 5376=(1616132, 4466763994, 4683736808190062, 16802550691045598969) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (5376+d))=(79232, 436053376, 457234656517632, 2516845025920340736) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 309 5632=(1695364, 4902817370, 5140971464707694, 19319395716965939705) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (5632+d))=(79232, 456336768, 478503314284032, 2756393949574288128) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 309 5888=(1774596, 5359154138, 5619474778991726, 22075789666540227833) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (5888+d))=(79232, 476620160, 499771972050432, 3006832426004632320) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 309 6144=(1853828, 5835774298, 6119246751042158, 25082622092544860153) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (6144+d))=(79232, 496903552, 521040629816832, 3268160455211373312) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 309 6400=(1933060, 6332677850, 6640287380858990, 28350782547756233465) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (6400+d))=(79232, 517186944, 542309287583232, 3540378037194511104) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 309 6656=(2012292, 6849864794, 7182596668442222, 31891160584950744569) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (6656+d))=(79232, 537470336, 563577945349632, 3823485171954045696) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 309 6912=(2091524, 7387335130, 7746174613791854, 35714645756904790265) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (6912+d))=(79232, 557753728, 584846603116032, 4117481859489977088) := by decide +kernel
private theorem cofactorSum7168 : moments 1048575 309 7168=(2170756, 7945088858, 8331021216907886, 39832127616394767353) := by
  rw [show 7168=6912+256 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (7168+d))=(79232, 578037120, 606115260882432, 4422368099802305280) := by decide +kernel
private theorem cofactorSum7424 : moments 1048575 309 7424=(2249988, 8523125978, 8937136477790318, 44254495716197072633) := by
  rw [show 7424=7168+256 from rfl,moments_add,cofactorSum7168,cofactorChunk7168]
  decide +kernel
private theorem cofactorChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (7424+d))=(79232, 598320512, 627383918648832, 4738143892891030272) := by decide +kernel
private theorem cofactorSum7680 : moments 1048575 309 7680=(2329220, 9121446490, 9564520396439150, 48992639609088102905) := by
  rw [show 7680=7424+256 from rfl,moments_add,cofactorSum7424,cofactorChunk7424]
  decide +kernel
private theorem cofactorChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (7680+d))=(79232, 618603904, 648652576415232, 5064809238756152064) := by decide +kernel
private theorem cofactorSum7936 : moments 1048575 309 7936=(2408452, 9740050394, 10213172972854382, 54057448847844254969) := by
  rw [show 7936=7680+256 from rfl,moments_add,cofactorSum7680,cofactorChunk7680]
  decide +kernel
private theorem cofactorChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (7936+d))=(79232, 638887296, 669921234181632, 5402364137397670656) := by decide +kernel
private theorem cofactorSum8192 : moments 1048575 309 8192=(2487684, 10378937690, 10883094207036014, 59459812985241925625) := by
  rw [show 8192=7936+256 from rfl,moments_add,cofactorSum7936,cofactorChunk7936]
  decide +kernel
private theorem cofactorChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (8192+d))=(79232, 659170688, 691189891948032, 5750808588815586048) := by decide +kernel
private theorem cofactorSum8448 : moments 1048575 309 8448=(2566916, 11038108378, 11574284098984046, 65210621574057511673) := by
  rw [show 8448=8192+256 from rfl,moments_add,cofactorSum8192,cofactorChunk8192]
  decide +kernel
private theorem cofactorChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (8448+d))=(79232, 679454080, 712458549714432, 6110142593009898240) := by decide +kernel
private theorem cofactorSum8704 : moments 1048575 309 8704=(2646148, 11717562458, 12286742648698478, 71320764167067409913) := by
  rw [show 8704=8448+256 from rfl,moments_add,cofactorSum8448,cofactorChunk8448]
  decide +kernel
private theorem cofactorChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (8704+d))=(79232, 699737472, 733727207480832, 6480366149980607232) := by decide +kernel
private theorem cofactorSum8960 : moments 1048575 309 8960=(2725380, 12417299930, 13020469856179310, 77801130317048017145) := by
  rw [show 8960=8704+256 from rfl,moments_add,cofactorSum8704,cofactorChunk8704]
  decide +kernel
private theorem cofactorChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (8960+d))=(79232, 720020864, 754995865247232, 6861479259727713024) := by decide +kernel
private theorem cofactorSum9216 : moments 1048575 309 9216=(2804612, 13137320794, 13775465721426542, 84662609576775730169) := by
  rw [show 9216=8960+256 from rfl,moments_add,cofactorSum8960,cofactorChunk8960]
  decide +kernel
private theorem cofactorChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (9216+d))=(79232, 740304256, 776264523013632, 7253481922251215616) := by decide +kernel
private theorem cofactorSum9472 : moments 1048575 309 9472=(2883844, 13877625050, 14551730244440174, 91916091499026945785) := by
  rw [show 9472=9216+256 from rfl,moments_add,cofactorSum9216,cofactorChunk9216]
  decide +kernel
private theorem cofactorChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 309 (9472+d))=(79232, 760587648, 797533180780032, 7656374137551115008) := by decide +kernel
private theorem cofactorSum9728 : moments 1048575 309 9728=(2963076, 14638212698, 15349263425220206, 99572465636578060793) := by
  rw [show 9728=9472+256 from rfl,moments_add,cofactorSum9472,cofactorChunk9472]
  decide +kernel
private theorem cofactorChunk9728 : (∑ d∈Finset.range 158,momentsAt 1048575 309 (9728+d))=(48901, 479547696, 502841717790201, 4931224379342725551) := by decide +kernel
private theorem cofactorSum9886 : moments 1048575 309 9886=(3011977, 15117760394, 15852105143010407, 104503690015920786344) := by
  rw [show 9886=9728+158 from rfl,moments_add,cofactorSum9728,cofactorChunk9728]
  decide +kernel
private theorem cofactorMoments : moments 1048575 309 9886=(3011977, 15117760394, 15852105143010407, 104503690015920786344) := cofactorSum9886
private theorem local_3498_309 : rankKerD 3498 309=3625506379 ∧ localMoment 3498 309=8831929042607 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3499_309 : rankKerD 3499 309=3627624365 ∧ localMoment 3499 309=8839505342240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3500_309 : rankKerD 3500 309=3629742970 ∧ localMoment 3500 309=8847085973635 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_3500_310 : rankKerD 3500 310=3640959365 ∧ localMoment 3500 310=8875675306855 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_4792_309 : rankKerD 4792 309=6884017712 ∧ localMoment 4792 309=22705517891883 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_4795_310 : rankKerD 4795 310=6914334750 ∧ localMoment 4795 310=22821691758390 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((400000000*(q:ℤ)+1)*3023106-q*15181925330)-
    ((400000000*(q:ℤ)+1)*15919386887572430-q*105000500641842639320)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((400000000*(q:ℤ)-H+1)*3011977-q*15117760394)-
    ((400000000*(q:ℤ)-H+1)*15852105143010407-q*104503690015920786344)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 10370821999+2590*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 3500 310 1295 q (400000000*q) H n₀ n₁ n₃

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
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5545500) :
    let W := weight 3500 1295 c3
    let T := 400000000 * q
    H ≤ T ∧ q * (310 + 2 * (3500 + 1295)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 9890 ≤ W ∧ wY * (9890 - 5) ≤ W - wf ∧
      q * 9890 ≤ T + 1 ∧ q * (9890 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 10370821999 + 2590 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (3500 * 1481546 + 1295 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5545500)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 3500 310 1295 9890 (400000000*q) := by
  let W := weight 3500 1295 (three f).card
  let H := mixed q f.F
  let T := 400000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := small_gate_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=10370821999+2590*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 310 q T 9890 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 309 q (T-H) 9885 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 310 q T 9890 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 310 q (400000000*q) 9890 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 309 q (T-H) 9885 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 309 q (400000000*q - H) 9885 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 3500 310 1295 9890 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -6671740484653289711212+1204775670191698*WF+3389242452245216*n₀+1694373630456846*n₁-361612512894896*n₃
        else -6671722496928239045458+1204775365982021*WF+3389241596453834*n₀+1694373202623674*n₁-361482829120732*n₃
      else
        if upper=false then -13343480952627188894680+2409551337371419*WF+6778484896017250*n₀+3388747256677720*n₁-723225024885798*n₃
        else -13343444977177087563172+2409550728952065*WF+6778483184434486*n₀+3388746401011376*n₁-722965657337470*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_3498_309.1, local_3498_309.2, local_3499_309.1, local_3499_309.2, local_3500_309.1, local_3500_309.2, local_3500_310.1, local_3500_310.2, local_4792_309.1, local_4792_309.2, local_4795_310.1, local_4795_310.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,40,3783262208,200,2736,430235,407687924,3783307308,0,0⟩ else ⟨true,40,1891631104,400,2761,430210,407711493,3783352408,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 3500 11130 11822944629 6501010 q (400032860*q) (350000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5545500) (ncap : (three f).card≤22423)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤350000000000000000*q := by
  have wt : weight 3500 1295 (three f).card+310*(f.WF-(wY-1))≤11822944629 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 400000000*q+310*mixed q f.F≤400032860*q := by omega
  exact labels_of_surplus hq f 3500 310 1295 9890 (400000000*q) 11822944629 (400032860*q) 20971 (350000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

private theorem geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (hi : WF≤5545500)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤22423)
    (lead : n₃≤WF-5242874)
    (failed : margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃≤0) :
    WF-5242874+2*(n₀+n₁)<419440 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163+8*n₃ ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  rw [encoded q hq upper] at failed
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤302626 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤22423 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤275668+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<419440 ∧
      (t:ℤ)+((n₀:ℤ)+n₁)<524288 ∧
      3*(t:ℤ)+4*((n₀:ℤ)+n₁)<1048576 ∧
      7*(t:ℤ)+8*((n₀:ℤ)+n₁)<2097163+8*n₃ ∧
      5*(t:ℤ)+6*((n₀:ℤ)+n₁)<2097152 := by
    rcases hq with rfl|rfl <;> cases upper <;> norm_num at failed <;>
      refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [failed,width,t0,tHi,n3Hi,n3Lo,lead',shell',n0,n1]
  obtain ⟨a,b,c,d,e⟩ := rates
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,
    by exact_mod_cast d,by exact_mod_cast e⟩

private theorem det_and_fourth_arith (wf a0 a1 a2 a3 : ℕ)
    (lo : 5242874 ≤ wf) (deriv : 3 * (wf - 5242874) + 4 * (a0 + a1) < 1048576)
    (fourth : 7 * (wf - 5242874) + 8 * (a0 + a1) < 2097163+8*a3)
    (part : 2097152 = a0 + a1 + a2 + a3) :
    3 * wf - 8 * 1048575 + 1 < 2 * (a2 * 2 + a3 * 5) ∧
      7 * wf + 2097152 + 8 < 8 * (a2 + a3) + 23 * 1048575 + min (8*a3) (wf-5242874) := by
  omega

/-- The paid alternative or the native determinant, fourth, plane, height,
ramification and derivative bounds for the low-gap shell. -/
theorem labels_or_geometry {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤22423) (lo : 5242874≤f.WF) (hi : f.WF≤5545500)
    (shell : f.WF≤5518542+2*(three f).card)
    (lead : (three f).card≤f.WF-5242874)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤350000000000000000*q ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF-5242874+2*(count f.k 0+count f.k 1)<419440) := by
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
        f.WF-5242874+2*(n₀+n₁)<419440 := by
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
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 419440) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 106 * q := by
    have h40 := window.height
    omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 22423 := by rw [h3eq]; exact low.n3Cap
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
        f.WF - 5242874 + 2*(n₀+n₁) < 419440 := by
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
      have wt : weight 3500 1295 (three f).card + 310 * (f.WF - (wY - 1)) ≤ 11822944629 := by
        unfold weight; norm_num [wY]; omega
      have ht : 400000000*q + 310*mixed q f.F ≤ 400032860*q := by omega
      have paySmall := payment_of_surplus f 3500 310 1295 9890 (400000000*q) 11822944629 (400032860*q)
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
