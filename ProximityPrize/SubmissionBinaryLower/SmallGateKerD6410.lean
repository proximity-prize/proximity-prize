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

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1482028+b*n₃)-1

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
    (many : ∀ z∈S,1482028≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1482028 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1482028)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1482028+b*t3) := by
      have h1 : 1 ≤ m * 1482028 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1482028 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1482028 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1482028 + b * t3) - 1 : ℕ) : ℤ) = _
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
    (many : ∀ z∈S,1482028≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1482028 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1482028)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1482028+b*t3) := by
      have h1 : 1 ≤ m * 1482028 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1482028 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1482028 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1482028 + b * t3) - 1 : ℕ) : ℤ) = _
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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem sourceSum256 : moments 1048575 360 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (256+d))=(86880, 33823180, 35466126139120, 14279895703977190) := by decide +kernel
private theorem sourceSum512 : moments 1048575 360 512=(119776, 39415500, 41330090286960, 15402844838288550) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (512+d))=(92288, 59018112, 61884900201600, 40103840783696640) := by decide +kernel
private theorem sourceSum768 : moments 1048575 360 768=(212064, 98433612, 103214990488560, 55506685621985190) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (768+d))=(92288, 82643840, 86658247939200, 78130890954474240) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 360 1024=(304352, 181077452, 189873238427760, 133637576576459430) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (1024+d))=(92288, 106269568, 111431595676800, 128841895166903040) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 360 1280=(396640, 287347020, 301304834104560, 262479471743362470) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (1280+d))=(92288, 129895296, 136204943414400, 192236853420983040) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 360 1536=(488928, 417242316, 437509777518960, 454716325164345510) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (1536+d))=(92288, 153521024, 160978291152000, 268315765716714240) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 360 1792=(581216, 570763340, 598488068670960, 723032090881059750) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (1792+d))=(92288, 177146752, 185751638889600, 357078632054096640) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 360 2048=(673504, 747910092, 784239707560560, 1080110722935156390) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (2048+d))=(92288, 200772480, 210524986627200, 458525452433130240) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 360 2304=(765792, 948682572, 994764694187760, 1538636175368286630) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (2304+d))=(92288, 224398208, 235298334364800, 572656226853815040) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 360 2560=(858080, 1173080780, 1230063028552560, 2111292402222101670) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (2560+d))=(92288, 248023936, 260071682102400, 699470955316151040) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 360 2816=(950368, 1421104716, 1490134710654960, 2810763357538252710) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (2816+d))=(92288, 271649664, 284845029840000, 838969637820138240) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 360 3072=(1042656, 1692754380, 1774979740494960, 3649732995358390950) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (3072+d))=(92288, 295275392, 309618377577600, 991152274365776640) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 360 3328=(1134944, 1988029772, 2084598118072560, 4640885269724167590) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (3328+d))=(92288, 318901120, 334391725315200, 1156018864953066240) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 360 3584=(1227232, 2306930892, 2418989843387760, 5796904134677233830) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (3584+d))=(92288, 342526848, 359165073052800, 1333569409582007040) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 360 3840=(1319520, 2649457740, 2778154916440560, 7130473544259240870) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (3840+d))=(92288, 366152576, 383938420790400, 1523803908252599040) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 360 4096=(1411808, 3015610316, 3162093337230960, 8654277452511839910) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (4096+d))=(92288, 389778304, 408711768528000, 1726722360964842240) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 360 4352=(1504096, 3405388620, 3570805105758960, 10380999813476682150) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (4352+d))=(92288, 413404032, 433485116265600, 1942324767718736640) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 360 4608=(1596384, 3818792652, 4004290222024560, 12323324581195418790) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (4608+d))=(92288, 437029760, 458258464003200, 2170611128514282240) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 360 4864=(1688672, 4255822412, 4462548686027760, 14493935709709701030) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (4864+d))=(92288, 460655488, 483031811740800, 2411581443351479040) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 360 5120=(1780960, 4716477900, 4945580497768560, 16905517153061180070) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (5120+d))=(92288, 484281216, 507805159478400, 2665235712230327040) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 360 5376=(1873248, 5200759116, 5453385657246960, 19570752865291507110) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 360 (5376+d))=(92288, 507906944, 532578507216000, 2931573935150826240) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 360 5632=(1965536, 5708666060, 5985964164462960, 22502326800442333350) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 22,momentsAt 1048575 360 (5632+d))=(7931, 44750662, 46924423981050, 264771364500857280) := by decide +kernel
private theorem sourceSum5654 : moments 1048575 360 5654=(1973467, 5753416722, 6032888588444010, 22767098164943190630) := by
  rw [show 5654=5632+22 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel

private theorem sourceMoments : moments 1048575 360 5654=(1973467, 5753416722, 6032888588444010, 22767098164943190630) := sourceSum5654
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 359 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (256+d))=(86728, 33757060, 35396794414764, 14249429590837330) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 359 512=(119624, 39349380, 41260758562604, 15372378725148690) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (512+d))=(92032, 58854528, 61713370200832, 39992767188578688) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 359 768=(211656, 98203908, 102974128763436, 55365145913727378) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (768+d))=(92032, 82414720, 86417998527232, 77914401806135680) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 359 1024=(303688, 180618628, 189392127290668, 133279547719863058) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (1024+d))=(92032, 105974912, 111122626853632, 128484806126809472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 359 1280=(395720, 286593540, 300514754144300, 261764353846672530) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (1280+d))=(92032, 129535104, 135827255180032, 191703980150600064) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 359 1536=(487752, 416128644, 436342009324332, 453468333997272594) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (1536+d))=(92032, 153095296, 160531883506432, 267571923877507456) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 359 1792=(579784, 569223940, 596873892830764, 721040257874780050) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (1792+d))=(92032, 176655488, 185236511832832, 356088637307531648) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 359 2048=(671816, 745879428, 782110404663596, 1077128895182311698) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (2048+d))=(92032, 200215680, 209941140159232, 457254120440672640) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 359 2304=(763848, 946095108, 992051544822828, 1534383015622984338) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (2304+d))=(92032, 223775872, 234645768485632, 571068373276930432) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 359 2560=(855880, 1169870980, 1226697313308460, 2105451388899914770) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (2560+d))=(92032, 247336064, 259350396812032, 697531395816305024) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 359 2816=(947912, 1417207044, 1486047710120492, 2802982784716219794) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (2816+d))=(92032, 270896256, 284055025138432, 836643188058796416) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 359 3072=(1039944, 1688103300, 1770102735258924, 3639625972775016210) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (3072+d))=(92032, 294456448, 308759653464832, 988403750004404608) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 359 3328=(1131976, 1982559748, 2078862388723756, 4628029722779420818) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (3328+d))=(92032, 318016640, 333464281791232, 1152813081653129600) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 359 3584=(1224008, 2300576388, 2412326670514988, 5780842804432550418) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (3584+d))=(92032, 341576832, 358168910117632, 1329871183004971392) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 359 3840=(1316040, 2642153220, 2770495580632620, 7110713987437521810) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (3840+d))=(92032, 365137024, 382873538444032, 1519578054059929984) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 359 4096=(1408072, 3007290244, 3153369119076652, 8630292041497451794) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (4096+d))=(92032, 388697216, 407578166770432, 1721933694818005376) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 359 4352=(1500104, 3395987460, 3560947285847084, 10352225736315457170) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (4352+d))=(92032, 412257408, 432282795096832, 1936938105279197568) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 359 4608=(1592136, 3808244868, 3993230080943916, 12289163841594654738) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (4608+d))=(92032, 435817600, 456987423423232, 2164591285443506560) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 359 4864=(1684168, 4244062468, 4450217504367148, 14453755127038161298) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (4864+d))=(92032, 459377792, 481692051749632, 2404893235310932352) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 359 5120=(1776200, 4703440260, 4931909556116780, 16858648362349093650) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (5120+d))=(92032, 482937984, 506396680076032, 2657843954881474944) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 359 5376=(1868232, 5186378244, 5438306236192812, 19516492317230568594) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 359 (5376+d))=(92032, 506498176, 531101308402432, 2923443444155134336) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 359 5632=(1960264, 5692876420, 5969407544595244, 22439935761385702930) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 17,momentsAt 1048575 359 (5632+d))=(6111, 34466040, 36140226797691, 203831032902015240) := by decide +kernel
private theorem cofactorSum5649 : moments 1048575 359 5649=(1966375, 5727342460, 6005547771392935, 22643766794287718170) := by
  rw [show 5649=5632+17 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel

private theorem cofactorMoments : moments 1048575 359 5649=(1966375, 5727342460, 6005547771392935, 22643766794287718170) := cofactorSum5649
private theorem local_1998_359 : rankKerD 1998 359=1314444279 ∧ localMoment 1998 359=1912403950632 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1999_359 : rankKerD 1999 359=1315816940 ∧ localMoment 1999 359=1915275702690 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_359 : rankKerD 2000 359=1317190320 ∧ localMoment 2000 359=1918150329310 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_360 : rankKerD 2000 360=1320536940 ∧ localMoment 2000 360=1923492092630 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2697_359 : rankKerD 2697 359=2449335087 ∧ localMoment 2697 359=4702513804298 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2700_360 : rankKerD 2700 360=2461348290 ∧ localMoment 2700 360=4731351743730 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((200000000*(q:ℤ)+1)*1973467-q*5753416722)-
    ((200000000*(q:ℤ)+1)*6032888588444010-q*22767098164943190630)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((200000000*(q:ℤ)-H+1)*1966375-q*5727342460)-
    ((200000000*(q:ℤ)-H+1)*6005547771392935-q*22643766794287718170)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 5928111999+1400*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 2000 360 700 q (200000000*q) H n₀ n₁ n₃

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
    let W := weight 2000 700 c3
    let T := 200000000 * q
    H ≤ T ∧ q * (360 + 2 * (2000 + 700)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 5653 ≤ W ∧ wY * (5653 - 5) ≤ W - wf ∧
      q * 5653 ≤ T + 1 ∧ q * (5653 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 5928111999 + 1400 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (2000 * 1482028 + 700 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5540540)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 2000 360 700 5653 (200000000*q) := by
  let W := weight 2000 700 (three f).card
  let H := mixed q f.F
  let T := 200000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := small_gate_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=5928111999+1400*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 360 q T 5653 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 359 q (T-H) 5648 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 360 q T 5653 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 360 q (200000000*q) 5653 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 359 q (T-H) 5648 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 359 q (200000000*q - H) 5648 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 2000 360 700 5653 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -2170608276039819932962+393269264792040*WF+1098404885274316*n₀+549058645514596*n₁-382455390567296*n₃
        else -2170594321418513883938+393269066188165*WF+1098404330574034*n₀+549058368237074*n₁-382406593085512*n₃
      else
        if upper=false then -4341216541226518749530+786538527617705*WF+2196809765056550*n₀+1098117288283870*n₁-764910779222308*n₃
        else -4341188631983906651482+786538130409955*WF+2196808655655986*n₀+1098116733728826*n₁-764813184258740*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_1998_359.1, local_1998_359.2, local_1999_359.1, local_1999_359.2, local_2000_359.1, local_2000_359.2, local_2000_360.1, local_2000_360.2, local_2697_359.1, local_2697_359.2, local_2700_360.1, local_2700_360.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,50,2421120041,200,2206,431247,510557884,2725490197,0,0⟩
  else ⟨true,50,1614080028,300,2218,431235,510572033,3228217780,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 2000 7093 7566041959 8279640 q (200038160*q) (350000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5540540) (ncap : (three f).card≤14873)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482028≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤22999) :
    S.card≤350000000000000000*q := by
  have wt : weight 2000 700 (three f).card+360*(f.WF-(wY-1))≤7566041959 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 200000000*q+360*mixed q f.F≤200038160*q := by omega
  exact labels_of_surplus hq f 2000 360 700 5653 (200000000*q) 7566041959 (200038160*q) 22999 (350000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

private theorem geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (hi : WF≤5540540)
    (shell : WF≤5520570+2*n₃) (ncap : n₃≤14873)
    (lead : n₃≤WF-5242874)
    (failed : margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃≤0) :
    WF-5242874+2*(n₀+n₁)<433453 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163 ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  rw [encoded q hq upper] at failed
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤297666 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤14873 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤277696+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<433453 ∧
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
    (ncap : (three f).card≤14873) (lo : 5242874≤f.WF) (hi : f.WF≤5540540)
    (shell : f.WF≤5520570+2*(three f).card)
    (lead : (three f).card≤f.WF-5242874)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482028≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤22999) :
    S.card≤350000000000000000*q ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF-5242874+2*(count f.k 0+count f.k 1)<433453) := by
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
        f.WF-5242874+2*(n₀+n₁)<433453 := by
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
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 23000)
    (z₀ : K) (rep : B6407NativeLabelAssembly.NativeAt f z₀ (P z₀) (Az z₀))
    (low : B6407NativeLabelAssembly.LowRepresentative rep) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 433453) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 106 * q := by
    have h40 := window.height
    omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 14873 := by rw [h3eq]; exact low.n3Cap
  have shell : f.WF ≤ 5520570 + 2 * (three f).card := by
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
        f.WF - 5242874 + 2*(n₀+n₁) < 433453 := by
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
      have wt : weight 2000 700 (three f).card + 360 * (f.WF - (wY - 1)) ≤ 7566041959 := by
        unfold weight; norm_num [wY]; omega
      have ht : 200000000*q + 360*mixed q f.F ≤ 200038160*q := by omega
      have paySmall := payment_of_surplus f 2000 360 700 5653 (200000000*q) 7566041959 (200038160*q)
        22999 (350000000000000000*q) (witness q) (by decide) (by decide)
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
