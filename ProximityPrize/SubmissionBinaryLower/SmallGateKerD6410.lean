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

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1481707+b*n₃)-1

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
    (many : ∀ z∈S,1481707≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481707 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481707)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481707+b*t3) := by
      have h1 : 1 ≤ m * 1481707 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481707 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481707 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481707 + b * t3) - 1 : ℕ) : ℤ) = _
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
    (many : ∀ z∈S,1481707≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481707 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481707)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481707+b*t3) := by
      have h1 : 1 ≤ m * 1481707 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481707 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481707 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481707 + b * t3) - 1 : ℕ) : ℤ) = _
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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem sourceSum256 : moments 1048575 356 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (256+d))=(86264, 33555530, 35185475260892, 14156676981889541) := by decide +kernel
private theorem sourceSum512 : moments 1048575 356 512=(119160, 39147850, 41049439408732, 15279626116200901) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (512+d))=(91264, 58363264, 61198243326592, 39658859745184768) := by decide +kernel
private theorem sourceSum768 : moments 1048575 356 768=(210424, 97511114, 102247682735324, 54938485861385669) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (768+d))=(91264, 81726848, 85696713419392, 77263972825041920) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 356 1024=(301688, 179237962, 187944396154716, 132202458686427589) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (1024+d))=(91264, 105090432, 110195183512192, 127412302592412672) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 356 1280=(392952, 284328394, 298139579666908, 259614761278840261) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (1280+d))=(91264, 128454016, 134693653604992, 190103849047297024) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 356 1536=(484216, 412782410, 432833233271900, 449718610326137285) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (1536+d))=(91264, 151817600, 159192123697792, 265338612189694976) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 356 1792=(575480, 564600010, 592025356969692, 715057222515832261) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (1792+d))=(91264, 175181184, 183690593790592, 353116592019606528) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 356 2048=(666744, 739781194, 775715950760284, 1068173814535438789) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (2048+d))=(91264, 198544768, 208189063883392, 453437788537031680) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 356 2304=(758008, 938325962, 983905014643676, 1521611603072470469) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (2304+d))=(91264, 221908352, 232687533976192, 566302201741970432) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 356 2560=(849272, 1160234314, 1216592548619868, 2087913804814440901) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (2560+d))=(91264, 245271936, 257186004068992, 691709831634422784) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 356 2816=(940536, 1405506250, 1473778552688860, 2779623636448863685) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (2816+d))=(91264, 268635520, 281684474161792, 829660678214388736) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 356 3072=(1031800, 1674141770, 1755463026850652, 3609284314663252421) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (3072+d))=(91264, 291999104, 306182944254592, 980154741481868288) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 356 3328=(1123064, 1966140874, 2061645971105244, 4589439056145120709) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (3328+d))=(91264, 315362688, 330681414347392, 1143192021436861440) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 356 3584=(1214328, 2281503562, 2392327385452636, 5732631077581982149) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (3584+d))=(91264, 338726272, 355179884440192, 1318772518079368192) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 356 3840=(1305592, 2620229834, 2747507269892828, 7051403595661350341) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (3840+d))=(91264, 362089856, 379678354532992, 1506896231409388544) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 356 4096=(1396856, 2982319690, 3127185624425820, 8558299827070738885) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (4096+d))=(91264, 385453440, 404176824625792, 1707563161426922496) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 356 4352=(1488120, 3367773130, 3531362449051612, 10265862988497661381) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (4352+d))=(91264, 408817024, 428675294718592, 1920773308131970048) := by decide +kernel
private theorem sourceSum4608 : moments 1048575 356 4608=(1579384, 3776590154, 3960037743770204, 12186636296629631429) := by
  rw [show 4608=4352+256 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (4608+d))=(91264, 432180608, 453173764811392, 2146526671524531200) := by decide +kernel
private theorem sourceSum4864 : moments 1048575 356 4864=(1670648, 4208770762, 4413211508581596, 14333162968154162629) := by
  rw [show 4864=4608+256 from rfl,moments_add,sourceSum4608,sourceChunk4608]
  decide +kernel
private theorem sourceChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (4864+d))=(91264, 455544192, 477672234904192, 2384823251604605952) := by decide +kernel
private theorem sourceSum5120 : moments 1048575 356 5120=(1761912, 4664314954, 4890883743485788, 16717986219758768581) := by
  rw [show 5120=4864+256 from rfl,moments_add,sourceSum4864,sourceChunk4864]
  decide +kernel
private theorem sourceChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (5120+d))=(91264, 478907776, 502170704996992, 2635663048372194304) := by decide +kernel
private theorem sourceSum5376 : moments 1048575 356 5376=(1853176, 5143222730, 5393054448482780, 19353649268130962885) := by
  rw [show 5376=5120+256 from rfl,moments_add,sourceSum5120,sourceChunk5120]
  decide +kernel
private theorem sourceChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (5376+d))=(91264, 502271360, 526669175089792, 2899046061827296256) := by decide +kernel
private theorem sourceSum5632 : moments 1048575 356 5632=(1944440, 5645494090, 5919723623572572, 22252695329958259141) := by
  rw [show 5632=5376+256 from rfl,moments_add,sourceSum5376,sourceChunk5376]
  decide +kernel
private theorem sourceChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (5632+d))=(91264, 525634944, 551167645182592, 3174972291969911808) := by decide +kernel
private theorem sourceSum5888 : moments 1048575 356 5888=(2035704, 6171129034, 6470891268755164, 25427667621928170949) := by
  rw [show 5888=5632+256 from rfl,moments_add,sourceSum5632,sourceChunk5632]
  decide +kernel
private theorem sourceChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (5888+d))=(91264, 548998528, 575666115275392, 3463441738800040960) := by decide +kernel
private theorem sourceSum6144 : moments 1048575 356 6144=(2126968, 6720127562, 7046557384030556, 28891109360728211909) := by
  rw [show 6144=5888+256 from rfl,moments_add,sourceSum5888,sourceChunk5888]
  decide +kernel
private theorem sourceChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (6144+d))=(91264, 572362112, 600164585368192, 3764454402317683712) := by decide +kernel
private theorem sourceSum6400 : moments 1048575 356 6400=(2218232, 7292489674, 7646721969398748, 32655563763045895621) := by
  rw [show 6400=6144+256 from rfl,moments_add,sourceSum6144,sourceChunk6144]
  decide +kernel
private theorem sourceChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (6400+d))=(91264, 595725696, 624663055460992, 4078010282522840064) := by decide +kernel
private theorem sourceSum6656 : moments 1048575 356 6656=(2309496, 7888215370, 8271385024859740, 36733574045568735685) := by
  rw [show 6656=6400+256 from rfl,moments_add,sourceSum6400,sourceChunk6400]
  decide +kernel
private theorem sourceChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (6656+d))=(91264, 619089280, 649161525553792, 4404109379415510016) := by decide +kernel
private theorem sourceSum6912 : moments 1048575 356 6912=(2400760, 8507304650, 8920546550413532, 41137683424984245701) := by
  rw [show 6912=6656+256 from rfl,moments_add,sourceSum6656,sourceChunk6656]
  decide +kernel
private theorem sourceChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (6912+d))=(91264, 642452864, 673659995646592, 4742751692995693568) := by decide +kernel
private theorem sourceSum7168 : moments 1048575 356 7168=(2492024, 9149757514, 9594206546060124, 45880435117979939269) := by
  rw [show 7168=6912+256 from rfl,moments_add,sourceSum6912,sourceChunk6912]
  decide +kernel
private theorem sourceChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (7168+d))=(91264, 665816448, 698158465739392, 5093937223263390720) := by decide +kernel
private theorem sourceSum7424 : moments 1048575 356 7424=(2583288, 9815573962, 10292365011799516, 50974372341243329989) := by
  rw [show 7424=7168+256 from rfl,moments_add,sourceSum7168,sourceChunk7168]
  decide +kernel
private theorem sourceChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (7424+d))=(91264, 689180032, 722656935832192, 5457665970218601472) := by decide +kernel
private theorem sourceSum7680 : moments 1048575 356 7680=(2674552, 10504753994, 11015021947631708, 56432038311461931461) := by
  rw [show 7680=7424+256 from rfl,moments_add,sourceSum7424,sourceChunk7424]
  decide +kernel
private theorem sourceChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (7680+d))=(91264, 712543616, 747155405924992, 5833937933861325824) := by decide +kernel
private theorem sourceSum7936 : moments 1048575 356 7936=(2765816, 11217297610, 11762177353556700, 62265976245323257285) := by
  rw [show 7936=7680+256 from rfl,moments_add,sourceSum7680,sourceChunk7680]
  decide +kernel
private theorem sourceChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (7936+d))=(91264, 735907200, 771653876017792, 6222753114191563776) := by decide +kernel
private theorem sourceSum8192 : moments 1048575 356 8192=(2857080, 11953204810, 12533831229574492, 68488729359514821061) := by
  rw [show 8192=7936+256 from rfl,moments_add,sourceSum7936,sourceChunk7936]
  decide +kernel
private theorem sourceChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (8192+d))=(91264, 759270784, 796152346110592, 6624111511209315328) := by decide +kernel
private theorem sourceSum8448 : moments 1048575 356 8448=(2948344, 12712475594, 13329983575685084, 75112840870724136389) := by
  rw [show 8448=8192+256 from rfl,moments_add,sourceSum8192,sourceChunk8192]
  decide +kernel
private theorem sourceChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (8448+d))=(91264, 782634368, 820650816203392, 7038013124914580480) := by decide +kernel
private theorem sourceSum8704 : moments 1048575 356 8704=(3039608, 13495109962, 14150634391888476, 82150853995638716869) := by
  rw [show 8704=8448+256 from rfl,moments_add,sourceSum8448,sourceChunk8448]
  decide +kernel
private theorem sourceChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (8704+d))=(91264, 805997952, 845149286296192, 7464457955307359232) := by decide +kernel
private theorem sourceSum8960 : moments 1048575 356 8960=(3130872, 14301107914, 14995783678184668, 89615311950946076101) := by
  rw [show 8960=8704+256 from rfl,moments_add,sourceSum8704,sourceChunk8704]
  decide +kernel
private theorem sourceChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (8960+d))=(91264, 829361536, 869647756388992, 7903446002387651584) := by decide +kernel
private theorem sourceSum9216 : moments 1048575 356 9216=(3222136, 15130469450, 15865431434573660, 97518757953333727685) := by
  rw [show 9216=8960+256 from rfl,moments_add,sourceSum8960,sourceChunk8960]
  decide +kernel
private theorem sourceChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (9216+d))=(91264, 852725120, 894146226481792, 8354977266155457536) := by decide +kernel
private theorem sourceSum9472 : moments 1048575 356 9472=(3313400, 15983194570, 16759577661055452, 105873735219489185221) := by
  rw [show 9472=9216+256 from rfl,moments_add,sourceSum9216,sourceChunk9216]
  decide +kernel
private theorem sourceChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (9472+d))=(91264, 876088704, 918644696574592, 8819051746610777088) := by decide +kernel
private theorem sourceSum9728 : moments 1048575 356 9728=(3404664, 16859283274, 17678222357630044, 114692786966099962309) := by
  rw [show 9728=9472+256 from rfl,moments_add,sourceSum9472,sourceChunk9472]
  decide +kernel
private theorem sourceChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (9728+d))=(91264, 899452288, 943143166667392, 9295669443753610240) := by decide +kernel
private theorem sourceSum9984 : moments 1048575 356 9984=(3495928, 17758735562, 18621365524297436, 123988456409853572549) := by
  rw [show 9984=9728+256 from rfl,moments_add,sourceSum9728,sourceChunk9728]
  decide +kernel
private theorem sourceChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (9984+d))=(91264, 922815872, 967641636760192, 9784830357583956992) := by decide +kernel
private theorem sourceSum10240 : moments 1048575 356 10240=(3587192, 18681551434, 19589007161057628, 133773286767437529541) := by
  rw [show 10240=9984+256 from rfl,moments_add,sourceSum9984,sourceChunk9984]
  decide +kernel
private theorem sourceChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (10240+d))=(91264, 946179456, 992140106852992, 10286534488101817344) := by decide +kernel
private theorem sourceSum10496 : moments 1048575 356 10496=(3678456, 19627730890, 20581147267910620, 144059821255539346885) := by
  rw [show 10496=10240+256 from rfl,moments_add,sourceSum10240,sourceChunk10240]
  decide +kernel
private theorem sourceChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (10496+d))=(91264, 969543040, 1016638576945792, 10800781835307191296) := by decide +kernel
private theorem sourceSum10752 : moments 1048575 356 10752=(3769720, 20597273930, 21597785844856412, 154860603090846538181) := by
  rw [show 10752=10496+256 from rfl,moments_add,sourceSum10496,sourceChunk10496]
  decide +kernel
private theorem sourceChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (10752+d))=(91264, 992906624, 1041137047038592, 11327572399200078848) := by decide +kernel
private theorem sourceSum11008 : moments 1048575 356 11008=(3860984, 21590180554, 22638922891895004, 166188175490046617029) := by
  rw [show 11008=10752+256 from rfl,moments_add,sourceSum10752,sourceChunk10752]
  decide +kernel
private theorem sourceChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 356 (11008+d))=(91264, 1016270208, 1065635517131392, 11866906179780480000) := by decide +kernel
private theorem sourceSum11264 : moments 1048575 356 11264=(3952248, 22606450762, 23704558409026396, 178055081669827097029) := by
  rw [show 11264=11008+256 from rfl,moments_add,sourceSum11008,sourceChunk11008]
  decide +kernel
private theorem sourceChunk11264 : (∑ d∈Finset.range 254,momentsAt 1048575 356 (11264+d))=(90551, 1031421102, 1081522365934178, 12319590223071465390) := by decide +kernel
private theorem sourceSum11518 : moments 1048575 356 11518=(4042799, 23637871864, 24786080774960574, 190374671892898562419) := by
  rw [show 11518=11264+254 from rfl,moments_add,sourceSum11264,sourceChunk11264]
  decide +kernel
private theorem sourceMoments : moments 1048575 356 11518=(4042799, 23637871864, 24786080774960574, 190374671892898562419) := sourceSum11518
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (0+d))=(32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 355 256=(32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (256+d))=(86108, 33487982, 35114646172250, 14125676305457855) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 355 512=(119004, 39080302, 40978610320090, 15248625439769215) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (512+d))=(91008, 58199680, 61026713324800, 39547786149412480) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 355 768=(210012, 97279982, 102005323644890, 54796411589181695) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (768+d))=(91008, 81497728, 85456464006400, 77047483675786880) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 355 1024=(301020, 178777710, 187461787651290, 131843895264968575) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (1024+d))=(91008, 104795776, 109886214688000, 127055213551140480) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 355 1280=(392028, 283573486, 297348002339290, 258899108816109055) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (1280+d))=(91008, 128093824, 134315965369600, 189570975775473280) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 355 1536=(483036, 411667310, 431663967708890, 448470084591582335) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (1536+d))=(91008, 151391872, 158745716051200, 264594770348785280) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 355 1792=(574044, 563059182, 590409683760090, 713064854940367615) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (1792+d))=(91008, 174689920, 183175466732800, 352126597271076480) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 355 2048=(665052, 737749102, 773585150492890, 1065191452211444095) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (2048+d))=(91008, 197987968, 207605217414400, 452166456542346880) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 355 2304=(756060, 935737070, 981190367907290, 1517357908753790975) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (2304+d))=(91008, 221286016, 232034968096000, 564714348162596480) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 355 2560=(847068, 1157023086, 1213225336003290, 2082072256916387455) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (2560+d))=(91008, 244584064, 256464718777600, 689770272131825280) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 355 2816=(938076, 1401607150, 1469690054780890, 2771842529048212735) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (2816+d))=(91008, 267882112, 280894469459200, 827334228450033280) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 355 3072=(1029084, 1669489262, 1750584524240090, 3599176757498246015) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (3072+d))=(91008, 291180160, 305324220140800, 977406217117220480) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 355 3328=(1120092, 1960669422, 2055908744380890, 4576582974615466495) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (3328+d))=(91008, 314478208, 329753970822400, 1139986238133386880) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 355 3584=(1211100, 2275147630, 2385662715203290, 5716569212748853375) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (3584+d))=(91008, 337776256, 354183721504000, 1315074291498532480) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 355 3840=(1302108, 2612923886, 2739846436707290, 7031643504247385855) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (3840+d))=(91008, 361074304, 378613472185600, 1502670377212657280) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 355 4096=(1393116, 2973998190, 3118459908892890, 8534313881460043135) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (4096+d))=(91008, 384372352, 403043222867200, 1702774495275761280) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 355 4352=(1484124, 3358370542, 3521503131760090, 10237088376735804415) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (4352+d))=(91008, 407670400, 427472973548800, 1915386645687844480) := by decide +kernel
private theorem cofactorSum4608 : moments 1048575 355 4608=(1575132, 3766040942, 3948976105308890, 12152475022423648895) := by
  rw [show 4608=4352+256 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorChunk4608 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (4608+d))=(91008, 430968448, 451902724230400, 2140506828448906880) := by decide +kernel
private theorem cofactorSum4864 : moments 1048575 355 4864=(1666140, 4197009390, 4400878829539290, 14292981850872555775) := by
  rw [show 4864=4608+256 from rfl,moments_add,cofactorSum4608,cofactorChunk4608]
  decide +kernel
private theorem cofactorChunk4864 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (4864+d))=(91008, 454266496, 476332474912000, 2378135043558948480) := by decide +kernel
private theorem cofactorSum5120 : moments 1048575 355 5120=(1757148, 4651275886, 4877211304451290, 16671116894431504255) := by
  rw [show 5120=4864+256 from rfl,moments_add,cofactorSum4864,cofactorChunk4864]
  decide +kernel
private theorem cofactorChunk5120 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (5120+d))=(91008, 477564544, 500762225593600, 2628271291017969280) := by decide +kernel
private theorem cofactorSum5376 : moments 1048575 355 5376=(1848156, 5128840430, 5377973530044890, 19299388185449473535) := by
  rw [show 5376=5120+256 from rfl,moments_add,cofactorSum5120,cofactorChunk5120]
  decide +kernel
private theorem cofactorChunk5376 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (5376+d))=(91008, 500862592, 525191976275200, 2890915570825969280) := by decide +kernel
private theorem cofactorSum5632 : moments 1048575 355 5632=(1939164, 5629703022, 5903165506320090, 22190303756275442815) := by
  rw [show 5632=5376+256 from rfl,moments_add,cofactorSum5376,cofactorChunk5376]
  decide +kernel
private theorem cofactorChunk5632 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (5632+d))=(91008, 524160640, 549621726956800, 3166067882982948480) := by decide +kernel
private theorem cofactorSum5888 : moments 1048575 355 5888=(2030172, 6153863662, 6452787233276890, 25356371639258391295) := by
  rw [show 5888=5632+256 from rfl,moments_add,cofactorSum5632,cofactorChunk5632]
  decide +kernel
private theorem cofactorChunk5888 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (5888+d))=(91008, 547458688, 574051477638400, 3453728227488906880) := by decide +kernel
private theorem cofactorSum6144 : moments 1048575 355 6144=(2121180, 6701322350, 7026838710915290, 28810099866747298175) := by
  rw [show 6144=5888+256 from rfl,moments_add,cofactorSum5888,cofactorChunk5888]
  decide +kernel
private theorem cofactorChunk6144 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (6144+d))=(91008, 570756736, 598481228320000, 3753896604343844480) := by decide +kernel
private theorem cofactorSum6400 : moments 1048575 355 6400=(2212188, 7272079086, 7625319939235290, 32563996471091142655) := by
  rw [show 6400=6144+256 from rfl,moments_add,cofactorSum6144,cofactorChunk6144]
  decide +kernel
private theorem cofactorChunk6400 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (6400+d))=(91008, 594054784, 622910979001600, 4066573013547761280) := by decide +kernel
private theorem cofactorSum6656 : moments 1048575 355 6656=(2303196, 7866133870, 8248230918236890, 36630569484638903935) := by
  rw [show 6656=6400+256 from rfl,moments_add,cofactorSum6400,cofactorChunk6400]
  decide +kernel
private theorem cofactorChunk6656 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (6656+d))=(91008, 617352832, 647340729683200, 4391757455100657280) := by decide +kernel
private theorem cofactorSum6912 : moments 1048575 355 6912=(2394204, 8483486702, 8895571647920090, 41022326939739561215) := by
  rw [show 6912=6656+256 from rfl,moments_add,cofactorSum6656,cofactorChunk6656]
  decide +kernel
private theorem cofactorChunk6912 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (6912+d))=(91008, 640650880, 671770480364800, 4729449929002532480) := by decide +kernel
private theorem cofactorSum7168 : moments 1048575 355 7168=(2485212, 9124137582, 9567342128284890, 45751776868742093695) := by
  rw [show 7168=6912+256 from rfl,moments_add,cofactorSum6912,cofactorChunk6912]
  decide +kernel
private theorem cofactorChunk7168 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (7168+d))=(91008, 663948928, 696200231046400, 5079650435253386880) := by decide +kernel
private theorem cofactorSum7424 : moments 1048575 355 7424=(2576220, 9788086510, 10263542359331290, 50831427303995480575) := by
  rw [show 7424=7168+256 from rfl,moments_add,cofactorSum7168,cofactorChunk7168]
  decide +kernel
private theorem cofactorChunk7424 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (7424+d))=(91008, 687246976, 720629981728000, 5442358973853220480) := by decide +kernel
private theorem cofactorSum7680 : moments 1048575 355 7680=(2667228, 10475333486, 10984172341059290, 56273786277848701055) := by
  rw [show 7680=7424+256 from rfl,moments_add,cofactorSum7424,cofactorChunk7424]
  decide +kernel
private theorem cofactorChunk7680 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (7680+d))=(91008, 710545024, 745059732409600, 5817575544802033280) := by decide +kernel
private theorem cofactorSum7936 : moments 1048575 355 7936=(2758236, 11185878510, 11729232073468890, 62091361822650734335) := by
  rw [show 7936=7680+256 from rfl,moments_add,cofactorSum7680,cofactorChunk7680]
  decide +kernel
private theorem cofactorChunk7936 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (7936+d))=(91008, 733843072, 769489483091200, 6205300148099825280) := by decide +kernel
private theorem cofactorSum8192 : moments 1048575 355 8192=(2849244, 11919721582, 12498721556560090, 68296661970750559615) := by
  rw [show 8192=7936+256 from rfl,moments_add,cofactorSum7936,cofactorChunk7936]
  decide +kernel
private theorem cofactorChunk8192 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (8192+d))=(91008, 757141120, 793919233772800, 6605532783746596480) := by decide +kernel
private theorem cofactorSum8448 : moments 1048575 355 8448=(2940252, 12676862702, 13292640790332890, 74902194754497156095) := by
  rw [show 8448=8192+256 from rfl,moments_add,cofactorSum8192,cofactorChunk8192]
  decide +kernel
private theorem cofactorChunk8448 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (8448+d))=(91008, 780439168, 818348984454400, 7018273451742346880) := by decide +kernel
private theorem cofactorSum8704 : moments 1048575 355 8704=(3031260, 13457301870, 14110989774787290, 81920468206239502975) := by
  rw [show 8704=8448+256 from rfl,moments_add,cofactorSum8448,cofactorChunk8448]
  decide +kernel
private theorem cofactorChunk8704 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (8704+d))=(91008, 803737216, 842778735136000, 7443522152087076480) := by decide +kernel
private theorem cofactorSum8960 : moments 1048575 355 8960=(3122268, 14261039086, 14953768509923290, 89363990358326579455) := by
  rw [show 8960=8704+256 from rfl,moments_add,cofactorSum8704,cofactorChunk8704]
  decide +kernel
private theorem cofactorChunk8960 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (8960+d))=(91008, 827035264, 867208485817600, 7881278884780785280) := by decide +kernel
private theorem cofactorSum9216 : moments 1048575 355 9216=(3213276, 15088074350, 15820976995740890, 97245269243107364735) := by
  rw [show 9216=8960+256 from rfl,moments_add,cofactorSum8960,cofactorChunk8960]
  decide +kernel
private theorem cofactorChunk9216 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (9216+d))=(91008, 850333312, 891638236499200, 8331543649823473280) := by decide +kernel
private theorem cofactorSum9472 : moments 1048575 355 9472=(3304284, 15938407662, 16712615232240090, 105576812892930838015) := by
  rw [show 9472=9216+256 from rfl,moments_add,cofactorSum9216,cofactorChunk9216]
  decide +kernel
private theorem cofactorChunk9472 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (9472+d))=(91008, 873631360, 916067987180800, 8794316447215140480) := by decide +kernel
private theorem cofactorSum9728 : moments 1048575 355 9728=(3395292, 16812039022, 17628683219420890, 114371129340145978495) := by
  rw [show 9728=9472+256 from rfl,moments_add,cofactorSum9472,cofactorChunk9472]
  decide +kernel
private theorem cofactorChunk9728 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (9728+d))=(91008, 896929408, 940497737862400, 9269597276955786880) := by decide +kernel
private theorem cofactorSum9984 : moments 1048575 355 9984=(3486300, 17708968430, 18569180957283290, 123640726617101765375) := by
  rw [show 9984=9728+256 from rfl,moments_add,cofactorSum9728,cofactorChunk9728]
  decide +kernel
private theorem cofactorChunk9984 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (9984+d))=(91008, 920227456, 964927488544000, 9757386139045412480) := by decide +kernel
private theorem cofactorSum10240 : moments 1048575 355 10240=(3577308, 18629195886, 19534108445827290, 133398112756147177855) := by
  rw [show 10240=9984+256 from rfl,moments_add,cofactorSum9984,cofactorChunk9984]
  decide +kernel
private theorem cofactorChunk10240 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (10240+d))=(91008, 943525504, 989357239225600, 10257683033484017280) := by decide +kernel
private theorem cofactorSum10496 : moments 1048575 355 10496=(3668316, 19572721390, 20523465685052890, 143655795789631195135) := by
  rw [show 10496=10240+256 from rfl,moments_add,cofactorSum10240,cofactorChunk10240]
  decide +kernel
private theorem cofactorChunk10496 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (10496+d))=(91008, 966823552, 1013786989907200, 10770487960271601280) := by decide +kernel
private theorem cofactorSum10752 : moments 1048575 355 10752=(3759324, 20539544942, 21537252674960090, 154426283749902796415) := by
  rw [show 10752=10496+256 from rfl,moments_add,cofactorSum10496,cofactorChunk10496]
  decide +kernel
private theorem cofactorChunk10752 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (10752+d))=(91008, 990121600, 1038216740588800, 11295800919408164480) := by decide +kernel
private theorem cofactorSum11008 : moments 1048575 355 11008=(3850332, 21529666542, 22575469415548890, 165722084669310960895) := by
  rw [show 11008=10752+256 from rfl,moments_add,cofactorSum10752,cofactorChunk10752]
  decide +kernel
private theorem cofactorChunk11008 : (∑ d∈Finset.range 256,momentsAt 1048575 355 (11008+d))=(91008, 1013419648, 1062646491270400, 11833621910893706880) := by decide +kernel
private theorem cofactorSum11264 : moments 1048575 355 11264=(3941340, 22543086190, 23638115906819290, 177555706580204667775) := by
  rw [show 11264=11008+256 from rfl,moments_add,cofactorSum11008,cofactorChunk11008]
  decide +kernel
private theorem cofactorChunk11264 : (∑ d∈Finset.range 249,momentsAt 1048575 355 (11264+d))=(88519, 1008054372, 1057020597429965, 12037830121968666420) := by decide +kernel
private theorem cofactorSum11513 : moments 1048575 355 11513=(4029859, 23551140562, 24695136504249255, 189593536702173334195) := by
  rw [show 11513=11264+249 from rfl,moments_add,cofactorSum11264,cofactorChunk11264]
  decide +kernel
private theorem cofactorMoments : moments 1048575 355 11513=(4029859, 23551140562, 24695136504249255, 189593536702173334195) := cofactorSum11513
private theorem local_1998_359 : rankKerD 4074 355=5651871385 ∧ localMoment 4074 355=16026408281675 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1999_359 : rankKerD 4075 355=5654705520 ∧ localMoment 4075 355=16038212046915 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_359 : rankKerD 4076 355=5657540366 ∧ localMoment 4076 355=16050021606805 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2000_360 : rankKerD 4076 356=5672770352 ∧ localMoment 4076 356=16095175678881 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2697_359 : rankKerD 5541 355=10574093551 ∧ localMoment 5541 355=40320289486415 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2700_360 : rankKerD 5544 356=10614558206 ∧ localMoment 5544 356=40499423402949 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((550000000*(q:ℤ)+1)*4042799-q*23637871864)-
    ((550000000*(q:ℤ)+1)*24786080774960574-q*190374671892898562419)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((550000000*(q:ℤ)-H+1)*4029859-q*23551140562)-
    ((550000000*(q:ℤ)-H+1)*24695136504249255-q*189593536702173334195)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 12078875463+2936*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 4076 356 1468 q (550000000*q) H n₀ n₁ n₃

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
    let W := weight 4076 1468 c3
    let T := 550000000 * q
    H ≤ T ∧ q * (356 + 2 * (4076 + 1468)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 11517 ≤ W ∧ wY * (11517 - 5) ≤ W - wf ∧
      q * 11517 ≤ T + 1 ∧ q * (11517 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 12078875463 + 2936 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (4076 * 1481707 + 1468 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5540540)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 4076 356 1468 11517 (550000000*q) := by
  let W := weight 4076 1468 (three f).card
  let H := mixed q f.F
  let T := 550000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := small_gate_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=12078875463+2936*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 356 q T 11517 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 355 q (T-H) 11512 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 356 q T 11517 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 356 q (550000000*q) 11517 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 355 q (T-H) 11512 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 355 q (550000000*q - H) 11512 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 4076 356 1468 11517 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -12265112612046085266004+2216398882740002*WF+6235831827997892*n₀+3117524869796440*n₁-626768775095092*n₃
        else -12265084800510277682864+2216398475724243*WF+6235830682863730*n₀+3117524297301170*n₁-626568065704200*n₃
      else
        if upper=false then -24530225201791923411022+4432797761450145*WF+12471663644657822*n₀+6235049733924610*n₁-1253537549050648*n₃
        else -24530169578720308244742+4432796947418627*WF+12471661354389498*n₀+6235048588934070*n₁-1253136130268864*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_1998_359.1, local_1998_359.2, local_1999_359.1, local_1999_359.2, local_2000_359.1, local_2000_359.2, local_2000_360.1, local_2000_360.2, local_2697_359.1, local_2697_359.2, local_2700_360.1, local_2700_360.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,44,3516437365,250,2502,430630,463699948,3516489764,0,0⟩ else ⟨true,44,3516437365,250,2502,430630,463699948,7032979528,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 4076 12941 13736283215 7465676 q (550037736*q) (350000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5540540) (ncap : (three f).card≤19846)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤350000000000000000*q := by
  have wt : weight 4076 1468 (three f).card+356*(f.WF-(wY-1))≤13736283215 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 550000000*q+356*mixed q f.F≤550037736*q := by omega
  exact labels_of_surplus hq f 4076 356 1468 11517 (550000000*q) 13736283215 (550037736*q) 20971 (350000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

private theorem geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (hi : WF≤5540540)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤19846)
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
  have n3Hi : (n₃:ℤ)≤19846 := by exact_mod_cast ncap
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
    (ncap : (three f).card≤19846) (lo : 5242874≤f.WF) (hi : f.WF≤5540540)
    (shell : f.WF≤5518542+2*(three f).card)
    (lead : (three f).card≤f.WF-5242874)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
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
  have ncap : (three f).card ≤ 19846 := by rw [h3eq]; exact low.n3Cap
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
      have wt : weight 4076 1468 (three f).card + 356 * (f.WF - (wY - 1)) ≤ 13736283215 := by
        unfold weight; norm_num [wY]; omega
      have ht : 550000000*q + 356*mixed q f.F ≤ 550037736*q := by omega
      have paySmall := payment_of_surplus f 4076 356 1468 11517 (550000000*q) 13736283215 (550037736*q)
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
