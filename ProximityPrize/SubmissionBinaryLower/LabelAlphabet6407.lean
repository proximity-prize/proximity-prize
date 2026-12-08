import ProximityPrize.SubmissionBinaryLower.GradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GradedTailPrice6407
import ProximityPrize.SubmissionBinaryLower.ScalarShell6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407LabelFibre B6407GradedTailInterpolation B6407GradedTailPrice B6407GradedTailSource
open B6402FibreSlice
open B6407GradedTailBox (InBox)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def exceptions {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

noncomputable def forced {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=3

noncomputable def charge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  (exceptions f).card+3*(forced f).card

private theorem select {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (big : 33000≤charge f) :
    ∃ E B : Finset I,E⊆exceptions f ∧ B⊆forced f ∧ Disjoint E B ∧ E.card+3*B.card=33000 := by
  let n := min (forced f).card 11000
  obtain ⟨B,sB,cB⟩ := Finset.exists_subset_card_eq (min_le_left (forced f).card 11000)
  have ecap : 33000-3*n≤(exceptions f).card := by
    unfold charge at big
    unfold n
    rcases le_or_gt (forced f).card 11000 with h|h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h.le]
      simp
  obtain ⟨E,sE,cE⟩ := Finset.exists_subset_card_eq ecap
  have disj : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro i hE hB
    have two := (Finset.mem_filter.mp (sE hE)).2.1
    have three := (Finset.mem_filter.mp (sB hB)).2
    omega
  refine ⟨E,B,sE,sB,disj,?_⟩
  rw [cE,cB]
  have h : n≤11000 := min_le_right _ _
  omega

private def atOrder {D : Type*} [DecidableEq D] (E B : Finset D) (i : D) : ℕ :=
  m+(if i∈E then s else 0)+(if i∈B then 3*s else 0)

private theorem seed_column_room (q j : ℕ) (cap : j≤12761) : q*j≤seed q := by
  unfold seed
  rw [Nat.mul_comm 350000000 q]
  exact Nat.mul_le_mul_left q (by omega)

private theorem source_size (q : ℕ) :
    Fintype.card (Columns 1048575 q W (seed q) d)=cols q := by
  rw [column_count,cols]
  apply Finset.sum_congr rfl
  intro j hj
  have jcap : j≤12761 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a : 1048575*j≤W := by change 1048575*j≤13381670999; omega
  have b := seed_column_room q j jcap
  have ax : W-1048575*j+1=W+1-1048575*j := by omega
  have bx : seed q-q*j+1=seed q+1-q*j := by omega
  rw [ax,bx]

private theorem primary_size {D : Type*} [Fintype D] [DecidableEq D]
    (N : Fintype.card D=2097152) (q : ℕ) (E B : Finset D) (disj : Disjoint E B) :
    Fintype.card (OrdRows (atOrder E B) q (seed q))=
       (2097152-E.card-B.card)*ordinary q m+E.card*ordinary q (m+s)+B.card*ordinary q (m+3*s) := by
  rw [ord_row_count]
  have rows (i : D) :
      (∑ j∈Finset.range (atOrder E B i),(atOrder E B i-j)*(seed q-q*j+1)) =
        ordinary q (atOrder E B i) := by
    unfold ordinary
    apply Finset.sum_congr rfl
    intro j hj
    have h : j<12751 := by
      have jh := Finset.mem_range.mp hj
      simp only [atOrder,m,s] at jh
      by_cases e : i∈E
      · have b : i∉B := fun h => Finset.disjoint_left.mp disj e h
        simp only [ite_eq_left e,ite_eq_right b] at jh
        omega
      · rw [ite_eq_right e] at jh
        split_ifs at jh <;> omega
    have b := seed_column_room q j (by omega)
    rw [show seed q-q*j+1=seed q+1-q*j by omega]
  simp only [rows]
  let R := (Finset.univ : Finset D) \ (E∪B)
  have part : (Finset.univ : Finset D)=R∪(E∪B) := by simp [R]
  have separation : Disjoint R (E∪B) := Finset.sdiff_disjoint
  have rcard : R.card=2097152-E.card-B.card := by
    rw [show R=(Finset.univ : Finset D)\(E∪B) by rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,N,Finset.card_union_of_disjoint disj,Nat.sub_sub]
  rw [part,Finset.sum_union separation,Finset.sum_union disj]
  have cr : (∑ i∈R,ordinary q (atOrder E B i))=R.card*ordinary q m := by
    rw [show R.card*ordinary q m=∑ _i∈R,ordinary q m by simp]
    apply Finset.sum_congr rfl
    intro i hi
    have none := (Finset.mem_sdiff.mp hi).2
    have e : i∉E := fun h => none (Finset.mem_union_left _ h)
    have b : i∉B := fun h => none (Finset.mem_union_right _ h)
    simp only [atOrder,ite_eq_right e,ite_eq_right b,add_zero]
  have ce : (∑ i∈E,ordinary q (atOrder E B i))=E.card*ordinary q (m+s) := by
    rw [show E.card*ordinary q (m+s)=∑ _i∈E,ordinary q (m+s) by simp]
    apply Finset.sum_congr rfl
    intro i hi
    have b : i∉B := fun z => Finset.disjoint_left.mp disj hi z
    simp only [atOrder,ite_eq_left hi,ite_eq_right b,add_zero]
  have cb : (∑ i∈B,ordinary q (atOrder E B i))=B.card*ordinary q (m+3*s) := by
    rw [show B.card*ordinary q (m+3*s)=∑ _i∈B,ordinary q (m+3*s) by simp]
    apply Finset.sum_congr rfl
    intro i hi
    have e : i∉E := fun z => Finset.disjoint_left.mp disj z hi
    simp only [atOrder,ite_eq_right e,ite_eq_left hi,add_zero]
  rw [cr,ce,cb,rcard]
  ring

private def witnessGT (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,239,4039747855,212,489,433205,2423593861,4039798902,0,0⟩
  else ⟨true,239,4039747855,212,489,433205,2423593861,8079597804,0,0⟩

private theorem priceGT (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 4500 d W 41249999 q (seed q) (990000000000000000*q) (witnessGT q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem labels_of_large_charge_band {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : mixed q f.F<106*q) (big : 33000≤charge f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*1000000000000000000 := by
  classical
  obtain ⟨E,B,sE,sB,disj,count⟩ := select f big
  have Hcap : mixed q f.F≤120*q := H.le.trans (Nat.mul_le_mul_right q (by decide))
  have two (i : I) (h : i∈E) : f.k i=2 := (Finset.mem_filter.mp (sE h)).2.1
  have ex (i : I) (h : i∈E) : exceptional f i := (Finset.mem_filter.mp (sE h)).2.2
  have three (i : I) (h : i∈B) : f.k i=3 := (Finset.mem_filter.mp (sB h)).2
  have bx (i : I) (h : i∈B) : exceptional f i := order_three_exceptional f i (three i h)
  choose tails td tl te alt using fun j : E => ordinate_alternative f j.1 (ex j.1 j.2)
  let T (i : I) : Polynomial K[X] := if h:i∈E then tails ⟨i,h⟩ else 1
  have tc (i : I) (hi : i∈E) : T i=tails ⟨i,hi⟩ := dite_eq_left hi
  have tn (i : I) (hi : i∈E) : T i≠0 := by
    rw [tc i hi]
    apply leadingCoeff_ne_zero.mp
    rw [tl ⟨i,hi⟩]
    exact leading_ne f i (ex i hi)
  have tb (i : I) (hi : i∈E) : InBox (T i) 2 (120*q) := by
    rw [tc i hi]
    refine ⟨?_, tail_seed_cap f i Hcap (ex i hi) _ (te ⟨i,hi⟩)⟩
    simpa [two i hi] using td ⟨i,hi⟩
  have seedRoom : q*d≤seed q := Nat.mul_le_mul_left q (by decide : d≤350000000) |>.trans_eq (Nat.mul_comm q 350000000)
  have tailRoom : 120*q*s≤seed q := by
    rcases hq with rfl|rfl <;> decide +kernel
  have cardBoth : E.card+B.card≤2097152 := by omega
  have fee : Fintype.card (OrdRows (atOrder E B) q (seed q))+
        E.card*(∑ l : Fin s, (s - l.val))*(2*(seed q+1)+120*q*(d+1)) <
      Fintype.card (Columns 1048575 q W (seed q) d) := by
    rw [source_size q,primary_size BinaryLargeGap.index_card q E B disj,tail_sum]
    simpa only [tailFee,Nat.mul_assoc] using surplus q E.card B.card hq cardBoth count
  obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩ :=
    interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le _ _ _) (atOrder E B) E T tn tb
      (by decide : 1048575*d≤W) seedRoom (by decide : 2*s≤d) tailRoom fee
  let Sbad := (E∪B).biUnion fun i => S.filter fun z => (leading f i).eval z=0
  let good := S\Sbad
  have Sbad_count : Sbad.card≤33000*(120*q) := by
    have ze (i : I) (hi : i∈E∪B) : exceptional f i :=
      (Finset.mem_union.mp hi).elim (ex i) (bx i)
    have c := seed_union_bound f Hcap (E∪B) ze S
    have room : (E∪B).card≤33000 := (Finset.card_union_le _ _).trans (by omega)
    exact c.trans (Nat.mul_le_mul_right _ room)
  have back {z : K} (h : z∈good) : z∈S := (Finset.mem_sdiff.mp h).1
  have safe (z : K) (h : z∈good) (i : I) (hi : i∈E∪B) : (leading f i).eval z≠0 := by
    intro hz
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
  have roots (z : K) (hz : z∈good) : BCHKSSubstitutionVanish.triEval G z (P z)=0 := by
    have on (i : I) (hi : i∈Az z) : (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [eval_linePow]
      exact (agree z (back hz) i).mp hi
    have bfit : B⊆Az z := by
      intro i hi
      exact (agree z (back hz) i).mpr (order_three_fits f i (three i hi) z
        (safe z hz i (Finset.mem_union_right _ hi)) (P z) (van z (back hz)))
    have miss (i : I) (hi : i∈E) (no : i∉Az z) :
        ((T i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0 := by
      rw [tc i hi,eval_linePow]
      rcases (alt ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with fit|root
      · exact False.elim (no ((agree z (back hz) i).mpr fit))
      · exact root
    have load : W<m*(Az z).card+s*(E.card+3*B.card) := by
      rw [count]
      exact (by decide : W<m*A+s*33000).trans_le (Nat.add_le_add_right
        (Nat.mul_le_mul_left m (many z (back hz))) _)
    exact B6407GradedTailRoot.capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
      m s W (Az z) E B bfit T on Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
  have deficit (z : K) (hz : z∈good) :
      (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)-
        (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(4500:ℤ)*((Az z).card-1482269)≤41249999 := by
    have lo_each (i : I) (_ : i∈Az z) : (9000:ℤ)≤(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      have h1 : m≤atOrder E B i := by unfold atOrder; omega
      have h2 := (P64LineOrder.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (atOrder E B i)).mp (Gord i)
      exact_mod_cast h1.trans h2
    have hsum : (Az z).card*(9000:ℤ)≤∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ) := by
      have := Finset.sum_le_sum lo_each
      simpa only [Finset.sum_const,nsmul_eq_mul] using this
    have hw : (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤W := by exact_mod_cast Gwt
    change (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤13381670999 at hw
    linarith only [hw,hsum]
  have good_count : good.card≤990000000000000000*q := by
    have hqcard := B6407CapSound.priced_labels u₀ u₁ 4500 d (seed q) W 41249999 q
      (990000000000000000*q) (witnessGT q) hq (priceGT q hq) G Gn Gwt Gd Gz
      good P Az (fun z hz => deg z (back hz)) roots (fun z hz => many z (back hz))
      (fun z hz => agree z (back hz)) (fun z hz => bad z (back hz)) deficit
    exact_mod_cast hqcard
  have union : S⊆good∪Sbad := by
    intro z hz
    by_cases hb : z∈Sbad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
  have rhs := (Finset.card_le_card union).trans (Finset.card_union_le good Sbad)
  rcases hq with rfl|rfl <;> omega

theorem labels_of_large_charge {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : mixed q f.F<106*q) (big : 33000≤charge f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 :=
  (labels_of_large_charge_band hq f H big S P Az deg van many agree bad).trans (by rcases hq with rfl|rfl <;> decide)

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → charge f<33000 →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407SpatialStationary.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed h out stat nonstat S P Az deg onF many agree bad gap dens
  by_cases big : 33000≤charge f
  · exact labels_of_large_charge hq f h big S P Az deg onF many agree bad
  · exact rest hq f lo hi seed h out stat nonstat (lt_of_not_ge big) S P Az deg onF many agree bad gap dens

theorem protocol_low_charge (labels : RemainingLabels) (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : B6407ScalarShell.RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) :
    ProtocolClaim 6408 78705137 268435456 :=
  B6407ScalarShell.protocol_on_shell (labels_reduction labels) band1b scalar band1bS

end ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet
