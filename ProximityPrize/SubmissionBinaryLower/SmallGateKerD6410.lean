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

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1481386+b*n₃)-1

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
    (many : ∀ z∈S,1481386≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481386 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481386)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481386+b*t3) := by
      have h1 : 1 ≤ m * 1481386 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481386 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481386 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481386 + b * t3) - 1 : ℕ) : ℤ) = _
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
    (many : ∀ z∈S,1481386≤(Az z).card)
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
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481386 hm (by decide)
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
        (2*m:ℤ)*((Az z).card-1481386)≤(s*Gmax:ℕ) := by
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
    have pos : 1≤2*(m*1481386+b*t3) := by
      have h1 : 1 ≤ m * 1481386 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481386 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481386 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481386 + b * t3) - 1 : ℕ) : ℤ) = _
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
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402PrimarySystem B6402SeedCoordinates B6407TotalDegree B6407MixedGradedShear
open B6407GateOrdinary (count DeterminantGate FourthGate)
open B6407SmallGateOrdinary (DerivativeGate Geometry)
open B6407MixedTotal (regular three regular_capture_cleared)
open B6407HybridP64 (linePow eval_linePow)
open B6401FactorBound (G_val)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_proj_eq (w s n : ℕ) (m0 m1 m2 m3 : ℕ)
    (h0 : ((∑ d ∈ Finset.range n, gradeCount s d : ℕ) : ℤ) = m0)
    (h1 : ((∑ d ∈ Finset.range n, d * gradeCount s d : ℕ) : ℤ) = m1)
    (h2 : ((∑ d ∈ Finset.range n, gradeCharge w s d : ℕ) : ℤ) = m2)
    (h3 : ((∑ d ∈ Finset.range n, d * gradeCharge w s d : ℕ) : ℤ) = m3) :
    moments w s n = (m0, m1, m2, m3) := by
  have p1 : (moments w s n).1 = ∑ d ∈ Finset.range n, gradeCount s d :=
    map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : (moments w s n).2.1 = ∑ d ∈ Finset.range n, d * gradeCount s d :=
    map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : (moments w s n).2.2.1 = ∑ d ∈ Finset.range n, gradeCharge w s d :=
    map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : (moments w s n).2.2.2 = ∑ d ∈ Finset.range n, d * gradeCharge w s d :=
    map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  apply Prod.ext
  · rw [p1]; exact Int.ofNat.inj h0
  apply Prod.ext
  · rw [p2]; exact Int.ofNat.inj h1
  apply Prod.ext
  · rw [p3]; exact Int.ofNat.inj h2
  · rw [p4]; exact Int.ofNat.inj h3

private theorem diag_lt (s d : ℕ) (h : d < s) : diagonalTop s d = d := by
  unfold diagonalTop; rw [min_eq_right (Nat.le_of_lt h), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_even (s k : ℕ) : diagonalTop s (s + 2 * k) = s := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_odd (s k : ℕ) (_hs : 1 ≤ s) : diagonalTop s (s + 2 * k + 1) = s - 1 := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_left (by omega)]

private theorem two_mul_tri (a : ℕ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have h : 2 ∣ a * (a + 1) := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' h

private theorem charge_lt_int (w s d : ℕ) (hw : 1 ≤ w) (hd : d < s) :
    2 * (gradeCharge w s d : ℤ) = (2 * (w : ℤ) - 1) * (d : ℤ) * ((d : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_lt s d hd]
  have hle : d * (d + 1) / 2 ≤ w * d * (d + 1) := by
    have h1 : d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
    have h2 : d * (d + 1) ≤ w * d * (d + 1) := Nat.mul_le_mul_right (d + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri d
  zify [hle] at *
  linarith

private theorem charge_even_int (w s k : ℕ) (hw : 1 ≤ w) :
    2 * (gradeCharge w s (s + 2 * k) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k) * ((s : ℤ) + 1) - (s : ℤ) * ((s : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_even s k]
  have hle : s * (s + 1) / 2 ≤ w * (s + 2 * k) * (s + 1) := by
    have h1 : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ _
    have h2 : s * (s + 1) ≤ w * (s + 2 * k) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri s
  zify [hle] at *
  linarith

private theorem charge_odd_int (w s k : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    2 * (gradeCharge w s (s + 2 * k + 1) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k + 1) * (s : ℤ) - ((s : ℤ) - 1) * (s : ℤ) := by
  unfold gradeCharge gradeCount
  rw [diag_odd s k hs, Nat.sub_add_cancel hs]
  have hle : (s - 1) * s / 2 ≤ w * (s + 2 * k + 1) * s := by
    have h1 : (s - 1) * s / 2 ≤ (s - 1) * s := Nat.div_le_self _ _
    have h2a : s - 1 ≤ w * (s + 2 * k + 1) := by
      calc s - 1 ≤ s + 2 * k + 1 := by omega
        _ = 1 * (s + 2 * k + 1) := by ring
        _ ≤ w * (s + 2 * k + 1) := Nat.mul_le_mul_right _ hw
    have h2 : (s - 1) * s ≤ w * (s + 2 * k + 1) * s := Nat.mul_le_mul_right s h2a
    exact h1.trans h2
  have ht : 2 * ((s - 1) * s / 2) = (s - 1) * s := by
    simpa [Nat.sub_add_cancel hs] using two_mul_tri (s - 1)
  zify [hle, hs] at *
  linarith

private theorem prefix_sums_int (w s L : ℕ) (hw : 1 ≤ w) (hL : L ≤ s) :
    2 * ((∑ d ∈ Finset.range L, gradeCount s d : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) + 1) ∧
    3 * ((∑ d ∈ Finset.range L, d * gradeCount s d : ℕ) : ℤ) = ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    6 * ((∑ d ∈ Finset.range L, gradeCharge w s d : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    24 * ((∑ d ∈ Finset.range L, d * gradeCharge w s d : ℕ) : ℤ) =
      (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) * (3 * (L : ℤ) - 2) := by
  induction L with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
    have hk : k < s := by omega
    have hgc : (gradeCount s k : ℤ) = (k : ℤ) + 1 := by
      unfold gradeCount; rw [diag_lt s k hk]; push_cast; ring
    have hch := charge_lt_int w s k hw hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h0, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h1, Nat.cast_mul, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h2]; push_cast; linarith
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h3, Nat.cast_mul]
      have hmul : 24 * ((k : ℤ) * (gradeCharge w s k : ℤ)) = 12 * (k : ℤ) * (2 * (gradeCharge w s k : ℤ)) := by ring
      rw [hmul, hch]; push_cast; ring

private theorem tail_pairs_sums_int (w s p : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    ((∑ d ∈ Finset.range (2 * p), gradeCount s (s + d) : ℕ) : ℤ) = (p : ℤ) * (2 * (s : ℤ) + 1) ∧
    ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCount s (s + d) : ℕ) : ℤ) =
      (p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1) ∧
    ((∑ d ∈ Finset.range (2 * p), gradeCharge w s (s + d) : ℕ) : ℤ) =
      (w : ℤ) * ((p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1)) - (p : ℤ) * s * s ∧
    6 * ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCharge w s (s + d) : ℕ) : ℤ) =
      3 * (2 * (w : ℤ) * ((2 * (s : ℤ) ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * ((p : ℤ) - 1)) -
        (2 * (s : ℤ) ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * ((p : ℤ) - 1)) +
      2 * (w : ℤ) * (4 * (s : ℤ) + 2) * ((p : ℤ) - 1) * p * (2 * p - 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have step : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have gce : (gradeCount s (s + 2 * k) : ℤ) = (s : ℤ) + 1 := by
      unfold gradeCount; rw [diag_even s k]; push_cast; ring
    have gco : (gradeCount s (s + 2 * k + 1) : ℤ) = (s : ℤ) := by
      unfold gradeCount; rw [diag_odd s k hs, Nat.sub_add_cancel hs]
    have che := charge_even_int w s k hw
    have cho := charge_odd_int w s k hw hs
    have ha : s + (2 * k + 1) = s + 2 * k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h0, ha, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h1, ha,
          Nat.cast_mul, Nat.cast_mul, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h2, ha]
      have h2sum : 2 * ((gradeCharge w s (s + 2 * k) : ℤ) + (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          2 * ((w : ℤ) * (((s : ℤ) + 2 * k) * ((s : ℤ) + 1) + ((s : ℤ) + 2 * k + 1) * (s : ℤ)) - (s : ℤ) * s) := by
        linarith
      push_cast; linarith
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, mul_add, mul_add, h3, ha,
          Nat.cast_mul, Nat.cast_mul]
      have hm1 : 6 * (((s + 2 * k : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k) : ℤ)) =
          3 * ((s : ℤ) + 2 * k) * (2 * (gradeCharge w s (s + 2 * k) : ℤ)) := by push_cast; ring
      have hm2 : 6 * (((s + 2 * k + 1 : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          3 * ((s : ℤ) + 2 * k + 1) * (2 * (gradeCharge w s (s + 2 * k + 1) : ℤ)) := by push_cast; ring
      rw [hm1, hm2, che, cho]; push_cast; ring

private theorem moments_closed_even (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1))) :
    moments w s (s + 2 * p) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  apply moments_proj_eq
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith

private theorem moments_closed_odd (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)) + 2 * (s + 1))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) +
      3 * ((s : ℤ) + 2 * p) * (s + 1))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s) +
      3 * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1)))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1)) +
      12 * ((s : ℤ) + 2 * p) * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1))) :
    moments w s (s + 2 * p + 1) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  have gce : (gradeCount s (s + 2 * p) : ℤ) = (s : ℤ) + 1 := by
    unfold gradeCount; rw [diag_even s p]; push_cast; ring
  have che := charge_even_int w s p hw
  have hs2 : ((s + 2 * p : ℕ) : ℤ) = (s : ℤ) + 2 * (p : ℤ) := by push_cast; ring
  apply moments_proj_eq
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hs2, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hm : 24 * (((s + 2 * p : ℕ) : ℤ) * (gradeCharge w s (s + 2 * p) : ℤ)) =
        12 * ((s : ℤ) + 2 * p) * (2 * (gradeCharge w s (s + 2 * p) : ℤ)) := by rw [hs2]; ring
    rw [che] at hm
    linarith

private theorem fbSourceMoments : moments 1048575 80 2826 = (224293, 321249436, 336854118481180, 634682052866264380) :=
  moments_closed_even 1048575 80 1373 224293 321249436 336854118481180 634682052866264380 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem fbCofactorMoments : moments 1048575 79 2821 = (221149, 316138690, 331495118228179, 623476228928157010) :=
  moments_closed_even 1048575 79 1371 221149 316138690 331495118228179 623476228928157010 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem regSourceMoments : moments 1048575 1104 34078 = (37029743, 641090708538, 672231669386351998, 15277188660216294352648) :=
  moments_closed_even 1048575 1104 16487 37029743 641090708538 672231669386351998 15277188660216294352648 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem regCofactorMoments : moments 1048575 1103 34073 = (36991251, 640322670028, 671426323445157631, 15256639652165938712608) :=
  moments_closed_even 1048575 1103 16485 36991251 640322670028 671426323445157631 15256639652165938712608 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem fbLoc_1000_80 : rankKerD 1000 80=77425820 ∧ localMoment 1000 80=53671516740 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1000_79 : rankKerD 1000 79=76501660 ∧ localMoment 1000 79=53004688580 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_999_79 : rankKerD 999 79=76345820 ∧ localMoment 999 79=52845844420 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_998_79 : rankKerD 998 79=76190139 ∧ localMoment 998 79=52687317942 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1400_80 : rankKerD 1400 80=153442020 ∧ localMoment 1400 80=147267457940 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1397_79 : rankKerD 1397 79=150931617 ∧ localMoment 1397 79=144505004028 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_12000_1104 : rankKerD 12000 1104=151965995960 ∧ localMoment 12000 1104=1272453094853980 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_12000_1103 : rankKerD 12000 1103=151834623104 ∧ localMoment 12000 1103=1271300857960876 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_11999_1103 : rankKerD 11999 1103=151808747960 ∧ localMoment 11999 1103=1270983075836020 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_11998_1103 : rankKerD 11998 1103=151782875023 ∧ localMoment 11998 1103=1270665346674750 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_12050_1104 : rankKerD 12050 1104=153263714435 ∧ localMoment 12050 1104=1288424287356830 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_12048_1103 : rankKerD 12048 1103=153079225448 ∧ localMoment 12048 1103=1286616771645500 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_16500_1104 : rankKerD 16500 1104=290878271210 ∧ localMoment 16500 1104=3307773211360480 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regLoc_16497_1103 : rankKerD 16497 1103=290516198543 ∧ localMoment 16497 1103=3302975978147652 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 1: Unboosted Fallback (`220000 ≤ n₀ + n₁`, `m = 1000`, `s = 80`, `b₃ = 400`, `J = 2825`) -/

def fbWeight (n₃ : ℕ) : ℕ := 2*(1000*1481386+400*n₃)-1
noncomputable def fbDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  1000+if i∈three f then 400 else 0

private def fbLocalCost (q T H mm k : ℕ) : ℤ :=
  (rankKerD mm 80 : ℤ)*(T+1) - q*(localMoment mm 80) -
    ((rankKerD (mm-k) 79 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (mm-k) 79))

private def fbGroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := fbLocalCost q T H 1000 2
  2097152*c+n₀*(fbLocalCost q T H 1000 0-c)+n₁*(fbLocalCost q T H 1000 1-c)+
    n₃*(fbLocalCost q T H 1400 3-c)

private theorem fb_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,fbLocalCost q T H (fbDepth f i) (f.k i)) =
      fbGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  classical
  let c := fbLocalCost q T H 1000 2
  have term (i : I) :
      fbLocalCost q T H (fbDepth f i) (f.k i) =
      c+(if f.k i=0 then fbLocalCost q T H 1000 0-c else 0)+
        (if f.k i=1 then fbLocalCost q T H 1000 1-c else 0)+
        (if f.k i=3 then fbLocalCost q T H 1400 3-c else 0) := by
    have h := kcap i; interval_cases k : f.k i <;> simp [fbDepth,three,k,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,fbGroupedCost,c]
  rfl

def FbSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F; let T := 400000000*q; let W := fbWeight (three f).card
  (∑ i,Fintype.card (Seeds (fbDepth f i) 80 q T))+
    Fintype.card (TotalSlots wY (W-f.WF) 79 q (T-H) 2820) <
    Fintype.card (TotalSlots wY W 80 q T 2825)+
    ∑ i,Fintype.card (Seeds (fbDepth f i-f.k i) 79 q (T-H))

private def fbSourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((400000000*(q:ℤ)+1)*224293-q*321249436)-
    ((400000000*(q:ℤ)+1)*336854118481180-q*634682052866264380)

private def fbCofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((400000000*(q:ℤ)-H+1)*221149-q*316138690)-
    ((400000000*(q:ℤ)-H+1)*331495118228179-q*623476228928157010)

def fbMargin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 2962771999+800*n₃
  fbSourcePart q W-fbCofactorPart q H W WF-2*fbGroupedCost q (400000000*q) H n₀ n₁ n₃

private theorem fbMargin_affine (q H : ℕ) (lo : 5*q≤H) (hi : H≤40*q) (qp : 0<q)
    (WF n₀ n₁ n₃ : ℤ) (a : 0<fbMargin q (5*q) WF n₀ n₁ n₃) (b : 0<fbMargin q (40*q) WF n₀ n₁ n₃) :
    0<fbMargin q H WF n₀ n₁ n₃ := by
  have eq : 35*(q:ℤ)*fbMargin q H WF n₀ n₁ n₃=
      (40*(q:ℤ)-H)*fbMargin q (5*q) WF n₀ n₁ n₃+((H:ℤ)-5*q)*fbMargin q (40*q) WF n₀ n₁ n₃ := by
    unfold fbMargin fbSourcePart fbCofactorPart fbGroupedCost fbLocalCost; push_cast; ring
  by_contra! fail
  have z0 : 0≤40*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) fail
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem fbEncoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    fbMargin q ((if upper then 40 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -490746615446694222952+88459282976714*WF+249216162766556*n₀+124544481701596*n₁-13697994939596*n₃
        else -490746470044715377962+88459275236499*WF+249216140960086*n₀+124544470803926*n₁-13697034671056*n₃
      else
        if upper=false then -981493229666521378730+176918565732279*WF+498432324910070*n₀+249088963091830*n₁-27395989844948*n₃
        else -981492938862563688750+176918550251849*WF+498432281297130*n₀+249088941296490*n₁-27394069307868*n₃ := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [fbMargin,fbSourcePart,fbCofactorPart,fbGroupedCost,fbLocalCost,fbLoc_1000_80.1, fbLoc_1000_80.2, fbLoc_1000_79.1, fbLoc_1000_79.2, fbLoc_999_79.1, fbLoc_999_79.2, fbLoc_998_79.1, fbLoc_998_79.2, fbLoc_1400_80.1, fbLoc_1400_80.2, fbLoc_1397_79.1, fbLoc_1397_79.2] <;> ring

private theorem fb_margin_pos (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (ncap : n₃≤25000) (hpair : 220000≤n₀+n₁) :
    0<fbMargin q ((if upper then 40 else 5)*q) WF n₀ n₁ n₃ := by
  rw [fbEncoded q hq upper]
  have wl : (5242874:ℤ)≤WF := by exact_mod_cast lo
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have n3Hi : (n₃:ℤ)≤25000 := by exact_mod_cast ncap
  have hp : (220000:ℤ)≤(n₀:ℤ)+n₁ := by exact_mod_cast hpair
  rcases hq with rfl|rfl <;> cases upper <;> norm_num <;>
    linarith only [wl,n0,n1,n3Lo,n3Hi,hp]

private theorem fb_arith (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 40 * q) (wcap : wf ≤ 5544494) :
    let W := fbWeight c3; let T := 400000000 * q
    H ≤ T ∧ q * (80 + 2 * (1000 + 400)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 2825 ≤ W ∧ wY * (2825 - 5) ≤ W - wf ∧
      q * 2825 ≤ T + 1 ∧ q * (2825 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 2962771999 + 800 * (c3 : ℤ) := by
  dsimp only [fbWeight, wY]
  have hpos : 1 ≤ 2 * (1000 * 1481386 + 400 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem fb_surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤40*q) (wcap : f.WF≤5544494)
    (positive : 0<fbMargin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    FbSurplus f := by
  classical
  let W := fbWeight (three f).card; let H := mixed q f.F; let T := 400000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := fb_arith q H f.WF (three f).card hq hH wcap
  have wc : (W:ℤ)=2962771999+800*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have depthLe (i : I) : fbDepth f i ≤ 1400 := by unfold fbDepth; split_ifs <;> decide
  have eq (i : I) : fbLocalCost q T H (fbDepth f i) (f.k i) =
      (Fintype.card (Seeds (fbDepth f i) 80 q T):ℤ) - Fintype.card (Seeds (fbDepth f i - f.k i) 79 q (T-H)) := by
    have a := Nat.mul_le_mul_left q (show 80+2*fbDepth f i≤80+2*1400 by have := depthLe i; omega)
    have b₀ := Nat.mul_le_mul_left q (show 79+2*(fbDepth f i-f.k i)≤80+2*1400 by have := depthLe i; omega)
    have r := seeds_exact (fbDepth f i) 80 q T (a.trans (loc.trans (by omega)))
    have r' := seeds_exact (fbDepth f i - f.k i) 79 q (T-H) (b₀.trans loc)
    have hT : H ≤ T := ht; unfold fbLocalCost; zify [hT] at r r'; omega
  have se := dimension_eq_moments 1048575 W 80 q T 2825 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 79 q (T-H) 2820 2 (by decide) (by decide) cw ct
  dsimp only at se ce; rw [fbSourceMoments] at se; rw [fbCofactorMoments] at ce; dsimp only at se ce
  zify [hw,ht] at se ce
  have sl : (linearDimension wY W 80 q T 2825 1:ℤ)=fbSourcePart q W := by
    unfold fbSourcePart; change (linearDimension 1048575 W 80 q (400000000*q) 2825 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 79 q (T-H) 2820 2:ℤ)=fbCofactorPart q H W f.WF := by
    unfold fbCofactorPart; change (linearDimension 1048575 (W-f.WF) 79 q (400000000*q - H) 2820 2:ℤ) = _
    dsimp only [T] at ce; rw [Nat.cast_sub (by exact hw : f.WF ≤ W), Nat.cast_sub ht] at ce; push_cast at ce; linear_combination ce
  have budget : (linearDimension wY (W-f.WF) 79 q (T-H) 2820 2:ℤ) +
      2*fbGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) < (linearDimension wY W 80 q T 2825 1:ℤ) := by
    rw [sl,cl,wc]; unfold fbMargin at positive; linarith only [positive]
  have lower := (linearDimension_bounds wY W 80 q T 2825 (by decide) sw).1
  have upper := (linearDimension_bounds wY (W-f.WF) 79 q (T-H) 2820 (by decide) cw).2
  rw [← fb_cost_grouped f T H kcap] at budget
  simp only [eq,Finset.sum_sub_distrib,←Nat.cast_sum] at budget
  unfold FbSurplus; dsimp only [W, H, T] at lower upper budget ⊢; omega

def witnessFb6419 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,13,2673868800,80,8001,424810,127123035,11372515370,0,0⟩ else ⟨true,13,2673868800,80,8001,424810,127123035,11372515370,0,0⟩

theorem price_fb6419 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1000 3145 3342445599 1677680 q (400003200*q) (100000000000000000*q) (witnessFb6419 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

/-! ### Part 2: Single-Cert `RegBoost` Specialist (`m = 12000`, `s = 1104`, `br = 50`, `b₃ = 4500`, `J = 34077`) -/

noncomputable def regWeight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(12000*1481386+50*(regular f).card+4500*(three f).card)-1

noncomputable def regDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  12000+(if i∈regular f then 50 else 0)+(if i∈three f then 4500 else 0)

noncomputable def regMiss {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 50 else 0

def RegSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F; let T := 800000000*q
  (∑ i,Fintype.card (Seeds (regDepth f i) 1104 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 12050 1104 50 34077 (T+1104*H))+
    Fintype.card (TotalSlots wY (regWeight f-f.WF) 1103 q (T-H) 34072) <
    Fintype.card (TotalSlots wY (regWeight f) 1104 q T 34077)+
    ∑ i,Fintype.card (Seeds (regDepth f i-f.k i) 1103 q (T-H))

private def regLocalCost (q T H mm k : ℕ) : ℤ :=
  (rankKerD mm 1104 : ℤ)*(T+1) - q*(localMoment mm 1104) -
    ((rankKerD (mm-k) 1103 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (mm-k) 1103))

private def regGroupedCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := regLocalCost q T H 12000 2
  2097152*c+(n₀:ℤ)*(regLocalCost q T H 12000 0-c)+
    n₁*(regLocalCost q T H 12000 1-c)+n₃*(regLocalCost q T H 16500 3-c)+
    nᵣ*(regLocalCost q T H 12050 2-c)

private theorem sum_ite_card_sg {J : Type} [Fintype J] [DecidableEq J]
    (p : J → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i : J, if p i then c else 0) = ((Finset.univ.filter p).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_ite_mem_card_sg {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset J) (c : ℤ) :
    (∑ i : J, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private theorem reg_local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,regLocalCost q T H (regDepth f i) (f.k i)) =
      regGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := regLocalCost q T H 12000 2
  have p (i : I) : regLocalCost q T H (regDepth f i) (f.k i) =
      c+(if f.k i=0 then regLocalCost q T H 12000 0-c else 0)+
      (if f.k i=1 then regLocalCost q T H 12000 1-c else 0)+
      (if f.k i=3 then regLocalCost q T H 16500 3-c else 0)+
      (if i∈regular f then regLocalCost q T H 12050 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;> simp [regDepth,regular,three,k,c] <;> split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib]
  rw [sum_ite_mem_card_sg (regular f),sum_ite_card_sg,sum_ite_card_sg,sum_ite_card_sg,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card]
  rfl

private def feeRows (m s b J : ℕ) : ℕ := b*(J+s-2*m+1)+b*(b-1)

def regExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 800000000*q
  ((W+1)*(((T:ℤ)+1)*37029743-q*641090708538) -
    (((T:ℤ)+1)*672231669386351998-q*15277188660216294352648)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*36991251-q*640322670028) -
    (((T:ℤ)-H+1)*671426323445157631-q*15256639652165938712608)) -
  2*(regGroupedCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 12050 1104 50 34077)*(T+1104*H+1))

def regEncodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper=false then -163914998077967407858938+29592360329364968*WF+82795696044420650*n₀+41396101415671514*n₁-9180946233960914*n₃+37880977550*nₑ
    else -163914758219543236064958+29592359034671183*WF+82795696707390230*n₀+41396103889901174*n₁-9179001037207064*n₃+42166312800*nₑ
  else
    if upper=false then -327829995951040196877410+59184720621738685*WF+165591391985345138*n₀+82792202779597154*n₁-18361892456446368*n₃+75761955100*nₑ
    else -327829516234191853289450+59184718032351115*WF+165591393311284298*n₀+82792207728056474*n₁-18358002062938668*n₃+84332625600*nₑ

private theorem reg_exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (hW : W=2*(12000*1481386+50*(nᵣ:ℤ)+4500*(n₃:ℤ))-1) :
    regExactMargin q W WF ((if upper then 40 else 5)*q) n₀ n₁ n₃ nᵣ =
      regEncodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [regExactMargin,regEncodedMargin,regGroupedCost,regLocalCost,feeRows,regLoc_12000_1104.1, regLoc_12000_1104.2, regLoc_12000_1103.1, regLoc_12000_1103.2, regLoc_11999_1103.1, regLoc_11999_1103.2, regLoc_11998_1103.1, regLoc_11998_1103.2, regLoc_12050_1104.1, regLoc_12050_1104.2, regLoc_12048_1103.1, regLoc_12048_1103.2, regLoc_16500_1104.1, regLoc_16500_1104.2, regLoc_16497_1103.1, regLoc_16497_1103.2,part] <;>
    ring

private theorem reg_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤40*q)
    (p : 0<regExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<regExactMargin q W WF (40*q) n₀ n₁ n₃ nᵣ) :
    0<regExactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (35*(q:ℤ))*regExactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((40*(q:ℤ))-H)*regExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*regExactMargin q W WF (40*q) n₀ n₁ n₃ nᵣ := by
    unfold regExactMargin regGroupedCost regLocalCost; push_cast; ring
  by_contra! n
  have left : 35*(q:ℤ)*regExactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤40*(q:ℤ)-H := by omega
  rcases (show 0<(H:ℤ)-5*q ∨ 0<40*(q:ℤ)-H by omega) with a|a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem cardinal_surplus_sg (a b c d e l u : ℕ)
    (low : l≤2*d) (high : 2*b≤u)
    (budget : (u:ℤ)+2*((a:ℤ)-(e:ℤ)+(c:ℤ))<(l:ℤ)) : a+c+b<d+e := by omega

private theorem sum_int_sub_sg {J : Type} [Fintype J] (a b : J → ℕ) :
    (∑ i : J, ((a i : ℤ) - (b i : ℤ))) = ((∑ i : J, a i : ℕ) : ℤ) - ((∑ i : J, b i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem reg_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2) (hi : H≤40*q) : q*34072≤800000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

private theorem reg_surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q) (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*34077≤regWeight f) (cofactorRoom : wY*34072≤regWeight f-f.WF)
    (pos : 0<regExactMargin q (regWeight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : RegSurplus f := by
  classical
  let T := 800000000*q; let H := mixed q f.F; let W := regWeight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by have c : 1≤W-f.WF := (by decide : 1≤wY*34072).trans cofactorRoom; omega
  have depth (i : I) : regDepth f i≤16550 := by unfold regDepth; split_ifs <;> decide
  have room1 (i : I) : q*(1104+2*regDepth f i)≤T+1 := by
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 1104)
    dsimp only [T] at *; rcases hq with rfl|rfl <;> omega
  have room2 (i : I) : q*(1103+2*(regDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (regDepth f i) (f.k i)).trans (depth i)
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1103)
    dsimp only [T, H] at *; rcases hq with rfl|rfl <;> omega
  have local_eq (i : I) : regLocalCost q T H (regDepth f i) (f.k i) =
      (Fintype.card (Seeds (regDepth f i) 1104 q T) : ℤ) -
        Fintype.card (Seeds (regDepth f i-f.k i) 1103 q (T-H)) := by
    have a := seeds_exact (regDepth f i) 1104 q T (room1 i)
    have b := seeds_exact (regDepth f i-f.k i) 1103 q (T-H) (room2 i)
    unfold regLocalCost; zify [hT] at a b; omega
  have rt : q*34077≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*34072≤T-H+1 := reg_cofactor_room q H hq height
  have se := dimension_eq_moments 1048575 W 1104 q T 34077 1 (by decide) (by decide) sourceRoom rt
  have ce := dimension_eq_moments 1048575 (W-f.WF) 1103 q (T-H) 34072 2 (by decide) (by decide) cofactorRoom rc
  dsimp only at se ce; rw [regSourceMoments] at se; rw [regCofactorMoments] at ce; dsimp only at se ce
  zify [hW,hT] at se ce
  have budget : (linearDimension wY (W-f.WF) 1103 q (T-H) 34072 2 : ℤ)+
      2*((∑ i,regLocalCost q T H (regDepth f i) (f.k i))+
        (regular f).card*(feeRows 12050 1104 50 34077)*(T+1104*H+1)) <
      (linearDimension wY W 1104 q T 34077 1 : ℤ) := by
    rw [reg_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1103 q (T-H) 34072 2 : ℤ) + _ <
      (linearDimension 1048575 W 1104 q T 34077 1 : ℤ)
    unfold regExactMargin at pos; dsimp only [T,H,W] at se ce pos ⊢; push_cast at se ce pos ⊢
    linarith only [se, ce, pos]
  have low := (linearDimension_bounds wY W 1104 q T 34077 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W-f.WF) 1103 q (T-H) 34072 (by decide) cofactorRoom).2
  simp only [local_eq] at budget; rw [sum_int_sub_sg] at budget
  unfold RegSurplus; dsimp only
  rw [B6402RegularSystem.card_tests 12050 1104 50 34077 _ (by decide) (by decide)]
  apply cardinal_surplus_sg _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 12050 1104 50 34077*(T+1104*H+1)):ℕ):ℤ)) < _
  push_cast; rw [←mul_assoc ((regular f).card:ℤ)]; push_cast at budget; exact budget

private theorem reg_enum_sg (S : Finset I) :
    ∃ r : Fin S.card→I,(∀ a,r a∈S) ∧ ∀ i∈S,∃ a,r a=i := by
  classical
  let e := S.equivFin
  refine ⟨fun a => (e.symm a).1,fun a => (e.symm a).2,?_⟩
  intro i hi; refine ⟨e ⟨i,hi⟩,?_⟩; simp

private theorem reg_site_sg {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ regDepth f i=12050 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => (by decide : (2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp hd).2)
  exact ⟨fibre.1,fibre.2,by (simp only [regDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem reg_counts_partition {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 ∧
    (regular f).card + (B6407LabelAlphabet.exceptions f).card = count f.k 2 := by
  classical
  constructor
  · have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,mul_one] at h
    have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j=count f.k j := by
      unfold BinaryLargeGap.fittedCount count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (kcap i)]
    rw [fc 0,fc 1,fc 2,fc 3] at h; exact_mod_cast h.symm
  · have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]; unfold count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hx : B6407LabelFibre.exceptional f i
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl ⟨h, hx⟩

private theorem reg_partition_rooms (wf n0 n1 n2 n3 nr ne : ℕ)
    (hi : wf ≤ 5544494) (hpair : n0 + n1 < 220000)
    (hN : n0 + n1 + n2 + n3 = 2097152) (hcard : nr + ne = n2) (hch : ne + 3 * n3 ≤ 75001) :
    n0 + n1 + n3 + nr + ne = 2097152 ∧
    1048575 * 34077 ≤ 2 * (12000 * 1481386 + 50 * nr + 4500 * n3) - 1 ∧
    1048575 * 34072 ≤ 2 * (12000 * 1481386 + 50 * nr + 4500 * n3) - 1 - wf := by
  omega

private theorem reg_weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regWeight f:ℤ)=2*(12000*1481386+50*((regular f).card:ℤ)+4500*((three f).card:ℤ))-1 := by
  unfold regWeight
  have hpos : 1≤2*(12000*1481386+50*(regular f).card+4500*(three f).card) := by omega
  rw [Nat.cast_sub hpos]; push_cast; ring

def witnessReg6419 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,127,4345774299,600,941,431870,1376424612,4345929716,0,0⟩ else ⟨true,127,4345774299,600,941,431870,1376424612,8691859432,0,0⟩

theorem price_reg6419 (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 12000 38493 40741759679 23151984 q (800044160*q) (1150000000000000000*q) (witnessReg6419 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem reg_capturing_equation {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q) (surplus : RegSurplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤38493 ∧
      E.card≤2097152*(40*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤800044160*q) ∧
      weightedSupportDegree Q wY+2*50*(regular f).card≤regWeight f+1104*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (regDepth f i) (f.k i) 1104≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*50 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        1481386≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let H := mixed q f.F; let T := 800000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := reg_enum_sg (regular f)
  have facts (r : R) := reg_site_sg f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (regDepth f i) 1104 q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regDepth f (reg r)) 1104 50 34077 (T+1104*H)))+
        Fintype.card (TotalSlots wY (regWeight f-wdeg wY f.F) 1103 q (T-mixed q f.F) 34072) <
      Fintype.card (TotalSlots wY (regWeight f) 1104 q T 34077)+
        (∑ i,Fintype.card (Seeds (regDepth f i-f.k i) 1103 q (T-H))) := by
    have tc : (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regDepth f (reg r)) 1104 50 34077 (T+1104*H))) =
        Fintype.card R*Fintype.card (B6402RegularSystem.Tests 12050 1104 50 34077 (T+1104*H)) := by
      simp only [fun r => (facts r).2.2,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]
    rw [tc,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 50=50 := by
    obtain ⟨r,hr⟩ := onto i hi; exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : regMiss f i≠0) : ∃ r : R,reg r=i ∧ 50=regMiss f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh; exact ⟨r,hr,by simp only [regMiss,ite_eq_left hh]⟩
    · exact (hi (by simp only [regMiss,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=regWeight f) (WF:=f.WF) (s:=1104) (q:=q) (T:=T) (H:=H) (J:=34077)
    (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (regDepth f) (regMiss f)
    reg (fun _ => 50) marks (regular f) (three f) 12000 50 4500 1481386
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*(40*q) := (ec.trans (Nat.mul_le_mul_right H r)).trans (Nat.mul_le_mul_left _ height)
  refine ⟨Q,E,proper,qcap.trans (by decide),exc,?_,wt,ordQ,fun z P Az safe => cap z safe P Az⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1104 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

/-! ### Part 3: Geometric Extraction (`B6407GateOrdinary.FourthGate` + `plane6410 < 423870` + `DerivGate`) -/

private theorem reg_geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ nₑ : ℕ) (lo : 5242874≤WF) (hi : WF≤5544494)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤25000)
    (hchg : nₑ+3*n₃≤75001) (lead : n₃≤WF-5242874)
    (failed : regEncodedMargin q upper WF n₀ n₁ n₃ nₑ≤0) :
    WF-5242874+2*(n₀+n₁)<423870 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163+8*n₃ ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤301620 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤25000 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have ne0 : (0:ℤ)≤nₑ := by positivity
  have chg' : (nₑ:ℤ)+3*n₃≤75001 := by exact_mod_cast hchg
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤275668+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<423870 ∧
      (t:ℤ)+((n₀:ℤ)+n₁)<524288 ∧
      3*(t:ℤ)+4*((n₀:ℤ)+n₁)<1048576 ∧
      7*(t:ℤ)+8*((n₀:ℤ)+n₁)<2097163+8*(n₃:ℤ) ∧
      5*(t:ℤ)+6*((n₀:ℤ)+n₁)<2097152 := by
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [regEncodedMargin, ite_true, ite_false, show (2:ℕ) ≠ 1 by decide,
        show (true = false) ↔ False by decide] at failed <;>
      refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [failed,width,t0,tHi,n3Hi,n3Lo,ne0,chg',lead',shell',n0,n1]
  obtain ⟨a,b,c,d,e⟩ := rates
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,
    by exact_mod_cast d,by exact_mod_cast e⟩

private theorem det_and_strong_fourth_arith (wf a0 a1 a2 a3 : ℕ)
    (lo : 5242874 ≤ wf) (deriv : 3 * (wf - 5242874) + 4 * (a0 + a1) < 1048576)
    (sfourth : 7 * (wf - 5242874) + 8 * (a0 + a1) < 2097163 + 8 * a3)
    (part : 2097152 = a0 + a1 + a2 + a3) :
    3 * wf - 8 * 1048575 + 1 < 2 * (a2 * 2 + a3 * 5) ∧
      7 * wf + 2097152 + 8 < 8 * (a2 + 2 * a3) + 23 * 1048575 := by
  omega

/-- Top-level `64.19` SmallGate structural breaker theorem:
for every `5242874 ≤ f.WF ≤ 5544494`, `mixed q f.F < 40 * q`, `charge f ≤ 75001`,
and low-representative shell `f.WF ≤ 5518542 + 2 * (three f).card`,
either the `64.19` RegBoost/Fallback interpolation has strict surplus (priced via `price_reg6419` / `price_fb6419`),
OR `B6407SmallGateOrdinary.Geometry f ∧ DerivativeGate f ∧ f.WF - 5242874 + 2*(n₀ + n₁) < 423870` holds! -/
theorem strong_gates_or_surplus_6419 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3)
    (hloWF : 5242874 ≤ f.WF) (hhiWF : f.WF ≤ 5544494)
    (hht : mixed q f.F < 40 * q)
    (lowCharge : B6407LabelAlphabet.charge f ≤ 75001)
    (shell : f.WF ≤ 5518542 + 2 * (three f).card)
    (lead : (three f).card ≤ f.WF - 5242874) :
    (RegSurplus f ∨ FbSurplus f) ∨
      (B6407SmallGateOrdinary.Geometry f ∧ DerivativeGate f ∧
        f.WF - 5242874 + 2 * (count f.k 0 + count f.k 1) < 423870) := by
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 40 * q := by rcases hq with rfl | rfl <;> omega
  let n₀ := count f.k 0; let n₁ := count f.k 1; let n₂ := count f.k 2; let n₃ := count f.k 3
  let nₑ := (B6407LabelAlphabet.exceptions f).card
  have h3 : (three f).card = n₃ := by unfold three n₃ count; congr 1
  have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by unfold three B6407LabelAlphabet.forced; congr 1
  have hch : nₑ + 3 * n₃ ≤ 75001 := by unfold B6407LabelAlphabet.charge at lowCharge; rw [← h3, h3f]; exact lowCharge
  have ncap : n₃ ≤ 25000 := by omega
  by_cases hpair : n₀ + n₁ < 220000
  · obtain ⟨hN, hcard⟩ := reg_counts_partition f kcap
    obtain ⟨part, srcRoom, cofRoom⟩ := reg_partition_rooms f.WF n₀ n₁ n₂ n₃ (regular f).card nₑ
      hhiWF hpair hN hcard hch
    have geometric (upper : Bool) (fail : regEncodedMargin q upper f.WF n₀ n₁ n₃ nₑ ≤ 0) :
        B6407SmallGateOrdinary.Geometry f ∧ DerivativeGate f ∧ f.WF - 5242874 + 2 * (n₀ + n₁) < 423870 := by
      obtain ⟨plane, height, deriv, sfourth, ram⟩ := reg_geometry_of_endpoint q hq upper f.WF n₀ n₁ n₃ nₑ
        hloWF hhiWF (h3 ▸ shell) ncap hch (h3 ▸ lead) fail
      have det := B6407GateOrdinary.determinant_sum f.k kcap
      obtain ⟨hdet, hsfourth⟩ := det_and_strong_fourth_arith f.WF n₀ n₁ n₂ n₃ hloWF deriv sfourth hN.symm
      refine ⟨⟨?_, ?_, Nat.lt_trans plane (by decide), Nat.lt_trans plane (by decide), height, ram⟩, deriv, plane⟩
      · unfold DeterminantGate; rw [det]; exact hdet
      · unfold B6407GateOrdinary.FourthGate; exact hsfourth
    by_cases aR : 0 < regEncodedMargin q false f.WF n₀ n₁ n₃ nₑ
    · by_cases bR : 0 < regEncodedMargin q true f.WF n₀ n₁ n₃ nₑ
      · left; left
        have wR := reg_weight_int f; rw [h3] at wR
        rw [← reg_exact_endpoint q hq false _ _ _ _ _ _ _ part wR] at aR
        rw [← reg_exact_endpoint q hq true _ _ _ _ _ _ _ part wR] at bR
        exact reg_surplus_of_margin hq f hhi kcap
          (by simpa [regWeight, wY, h3] using srcRoom)
          (by simpa [regWeight, wY, h3] using cofRoom)
          (reg_endpoint_positive q _ _ _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) hlo hhi aR bR)
      · exact Or.inr (geometric true (le_of_not_gt bR))
    · exact Or.inr (geometric false (le_of_not_gt aR))
  · left; right
    have hpairGe : 220000 ≤ n₀ + n₁ := by omega
    have a := fb_margin_pos q hq false f.WF n₀ n₁ n₃ hloWF ncap hpairGe
    have b := fb_margin_pos q hq true f.WF n₀ n₁ n₃ hloWF ncap hpairGe
    exact fb_surplus_of_margin hq f kcap hhi hhiWF (fbMargin_affine q _ hlo hhi (by omega) _ _ _ _ a b)


private theorem reg_order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (12000+r+t) k 1104≤l+2*r) :
    (2*12000:ℤ)+2*t+1104*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem reg_cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF≤5544494) (n3 : (three f).card≤25000)
    (wt : weightedSupportDegree Q wY+2*50*(regular f).card≤regWeight f+1104*(f.WF-(wY-1))) :
    weightedSupportDegree Q wY≤40741759679 := by
  have hwY : wY = 1048575 := rfl
  have h1 : f.WF - (wY - 1) ≤ 4495920 := by rw [hwY]; omega
  have h2 : regWeight f ≤ 35778263999 + 2 * 50 * (regular f).card := by
    unfold regWeight
    have hstep : 2 * (12000 * 1481386 + 50 * (regular f).card + 4500 * (three f).card) ≤
        2 * (12000 * 1481386 + 50 * (regular f).card + 4500 * 25000) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4500 n3) _)
    have hsub := Nat.sub_le_sub_right hstep 1
    have heq : 2 * (12000 * 1481386 + 50 * (regular f).card + 4500 * 25000) - 1 =
        35778263999 + 2 * 50 * (regular f).card := by
      have : 2 * (12000 * 1481386 + 50 * (regular f).card + 4500 * 25000) =
          (35778263999 + 2 * 50 * (regular f).card) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    exact hsub.trans_eq heq
  have h4 : 1104 * (f.WF - (wY - 1)) ≤ 4963495680 :=
    (Nat.mul_le_mul_left 1104 h1).trans (by norm_num)
  have h5 : weightedSupportDegree Q wY + 2 * 50 * (regular f).card ≤
      40741759679 + 2 * 50 * (regular f).card := by
    calc weightedSupportDegree Q wY + 2 * 50 * (regular f).card
        ≤ regWeight f + 1104 * (f.WF - (wY - 1)) := wt
      _ ≤ (35778263999 + 2 * 50 * (regular f).card) + 4963495680 := Nat.add_le_add h2 h4
      _ = 40741759679 + 2 * 50 * (regular f).card := by ring
  exact Nat.le_of_add_le_add_right h5

private theorem reg_cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*50*(regular f).card≤regWeight f+1104*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (regDepth f i) (f.k i) 1104≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*50 else 0))
    (gap : G_val f.WF f.k Az≤20971) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(12000:ℤ)*((Az.card:ℤ)-1481386)≤23151984 := by
  classical
  have site (i : I) :
      (2*12000:ℤ)+(if i∈three f then (2*4500:ℤ) else 0)+1104*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := reg_order_at (f.k i) (if i∈regular f then 50 else 0)
      (if i∈three f then 4500 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [regDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) := by
    have hsum : (∑ i∈Az,B6402ResidualGap.charge (f.k i)) =
        (((Az.filter fun i => f.k i = 1).card + 3 * (Az.filter fun i => f.k i = 2).card +
          5 * (Az.filter fun i => 3 ≤ f.k i).card : ℕ) : ℤ) -
        ((Az.filter fun i => f.k i = 0).card : ℤ) := by
      have term (i : I) : B6402ResidualGap.charge (f.k i) = (if f.k i = 1 then (1:ℤ) else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) -
          (if f.k i = 0 then 1 else 0) := by
        unfold B6402ResidualGap.charge; split_ifs <;> omega
      simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    unfold G_val; omega
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) :=
    Finset.sum_congr rfl fun i _ => by unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*50*(regular f).card≤
      2*(12000*1481386+50*(regular f).card+4500*(three f).card)-1+1104*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold regWeight at h
    have hpos : 1≤2*(12000*1481386+50*(regular f).card+4500*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤20971 := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

/-! ### Part 4: Top-Level `64.19` Single-Cert SmallGate Theorem (`plane6410 < 423870`) -/

theorem strong_gates_or_payment_6410 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : B6407NativeLabelAssembly.ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (B6407NativeLabelAssembly.NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 20972)
    (z₀ : K) (rep : B6407NativeLabelAssembly.NativeAt f z₀ (P z₀) (Az z₀))
    (low : B6407NativeLabelAssembly.LowRepresentative rep) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 423870) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hhi : mixed q f.F ≤ 40 * q := by have h40 := window.height; omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 25000 := by rw [h3eq]; exact low.n3Cap
  have shell : f.WF ≤ 5518542 + 2 * (three f).card := by
    rw [h3eq, ← rep.weight]; exact low.weightHi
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
  have lowCharge : B6407LabelAlphabet.charge f ≤ 75001 := by
    have := window.charge; omega
  have hdegS (z : K) (hz : z ∈ S) : (P z).natDegree ≤ wY := by
    obtain ⟨d⟩ := native z hz; exact d.message ▸ d.D.hPdeg
  have hvanS (z : K) (hz : z ∈ S) : evalContact (evalZContact f.F z) (P z) = 0 := by
    obtain ⟨d⟩ := native z hz; rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
  have hmanyS (z : K) (hz : z ∈ S) : 1481386 ≤ (Az z).card := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet]; exact d.D.hAz_card
  have hagreeS (z : K) (hz : z ∈ S) (i : I) :
      i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet, d.fullFits, d.message, d.received]
  have hforcedS (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    intro i hi; obtain ⟨d⟩ := native z hz; rw [← d.fitSet]
    exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
  have hgapS (z : K) (hz : z ∈ S) : G_val f.WF f.k (Az z) ≤ 20971 := by
    have := gap z hz; omega
  rcases strong_gates_or_surplus_6419 hq f kcap window.lower window.weightCap window.height lowCharge shell lead with (surpR | surpF) | geom
  · left
    obtain ⟨Q, E, proper, qcap, exc, upper, wt, ordQ, cap⟩ := reg_capturing_equation hq f hhi surpR
    have qw : weightedSupportDegree Q wY ≤ 40741759679 := reg_cleaned_weight window.weightCap ncap wt
    let G := S \ E
    have memS {z : K} (hz : z ∈ G) : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have notE {z : K} (hz : z ∈ G) : z ∉ E := (Finset.mem_sdiff.mp hz).2
    have roots (z : K) (hz : z ∈ G) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 :=
      cap z (P z) (Az z) (notE hz) (hdegS z (memS hz)) (hvanS z (memS hz))
        (fun i => by rw [eval_linePow]; exact hagreeS z (memS hz) i)
        (hmanyS z (memS hz)) (hforcedS z (memS hz))
    have deficit (z : K) (hz : z ∈ G) :
        (weightedSupportDegree Q wY:ℤ)-
          (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
          2*(12000:ℤ)*((Az z).card-B6407HybridP64.A)≤23151984 := by
      simpa only [B6407HybridP64.A, Nat.cast_ofNat] using
        reg_cleaned_deficit kcap (hforcedS z (memS hz)) wt ordQ (hgapS z (memS hz))
    have ticket : B6407NativeLabelAssembly.SliceTicket u₀ u₁ q G P Az (1150000000000000000*q) :=
      B6407NativeLabelAssembly.SliceTicket.lineOrder Q 12000 38493 (800044160*q) 40741759679 23151984
        (witnessReg6419 q) (price_reg6419 q hq) proper qcap upper qw roots deficit
    refine ⟨E, 1, fun _ => G, fun _ => 1150000000000000000*q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
    · intro z hz
      by_cases hE : z ∈ E
      · exact Finset.mem_union_left _ hE
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, hE⟩⟩)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      omega
  · left
    have hw := window.weightCap
    have wt : B6410BoostedTicket.weight 1000 400 (three f).card + 80 * (f.WF - (wY - 1)) ≤ 3342445599 := by
      unfold B6410BoostedTicket.weight; norm_num [wY]; omega
    have ht : 400000000*q + 80*mixed q f.F ≤ 400003200*q := by omega
    have surpB : B6410BoostedTicket.Surplus f 1000 80 400 2825 (400000000*q) := surpF
    have paySmall := B6410BoostedTicket.payment_of_surplus f 1000 80 400 2825 (400000000*q) 3342445599 (400003200*q)
      20971 (100000000000000000*q) (witnessFb6419 q) (by decide) (by decide)
      (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap surpB wt ht (price_fb6419 q hq) S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgapS
    obtain ⟨E, n, parts, cost, sub, cov, tickets, total⟩ := paySmall
    refine ⟨E, n, parts, cost, sub, cov, tickets, total.trans ?_⟩
    omega
  · exact Or.inr geom

end ProximityPrize.SubmissionBinaryLower.B6410SmallGate
