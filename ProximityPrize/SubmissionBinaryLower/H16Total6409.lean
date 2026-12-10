import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.H16TotalFamily6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6402FilteredJets B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407Table4Common
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow BadOn6407)
open B6401FactorBound (G_val)
open B6407MixedTotal (regular three regular_capture_cleared)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Part 1: Fast Kernel Receipts for `(m=7500, b=150, s=1500, boost=2625, J=21600)` -/

private def lmStep (m s q : ℕ) : ℕ :=
  let n := m - q
  B6402LocalMoments.basic q n +
    (if q + 1 ≤ s then B6402LocalMoments.basic (q + 1) n else 0) +
    (if q + 2 ≤ s then B6402LocalMoments.high q n (s - q + 1 - 2) else 0)

private def lmLoop (m s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => lmLoop m s k (acc + lmStep m s k)

private def localMomentFast (m s : ℕ) : ℕ := lmLoop m s (min (s + 1) m) 0

private theorem lmLoop_eq (m s : ℕ) : ∀ k acc,
    lmLoop m s k acc = acc + ∑ q ∈ Finset.range k, lmStep m s q
  | 0, acc => by simp [lmLoop]
  | k + 1, acc => by
    rw [lmLoop, lmLoop_eq m s k, Finset.sum_range_succ]
    omega

private theorem localMomentFast_eq (m s : ℕ) : localMomentFast m s = localMoment m s := by
  unfold localMomentFast localMoment
  rw [lmLoop_eq, zero_add]
  rfl

private def momAdd (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def momLoop (w s : ℕ) : ℕ → (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | 0, acc => acc
  | n + 1, acc => momLoop w s n (momAdd acc (B6407TotalDegree.momentsAt w s n))

private def momentsFast (w s n : ℕ) : ℕ × ℕ × ℕ × ℕ := momLoop w s n (0, 0, 0, 0)

private theorem momLoop_eq (w s : ℕ) : ∀ n acc,
    momLoop w s n acc = momAdd acc (B6407TotalDegree.moments w s n)
  | 0, acc => by
    rcases acc with ⟨a1, a2, a3, a4⟩
    simp [momLoop, momAdd, B6407TotalDegree.moments]
  | n + 1, acc => by
    rw [momLoop, momLoop_eq w s n]
    have hstep : B6407TotalDegree.moments w s (n + 1) =
        B6407TotalDegree.moments w s n + B6407TotalDegree.momentsAt w s n := by
      unfold B6407TotalDegree.moments
      exact Finset.sum_range_succ _ n
    rw [hstep]
    rcases acc with ⟨a1, a2, a3, a4⟩
    rcases B6407TotalDegree.momentsAt w s n with ⟨b1, b2, b3, b4⟩
    rcases B6407TotalDegree.moments w s n with ⟨c1, c2, c3, c4⟩
    simp only [momAdd, Prod.mk.injEq, Prod.fst_add, Prod.snd_add]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem momentsFast_eq (w s n : ℕ) : momentsFast w s n = B6407TotalDegree.moments w s n := by
  unfold momentsFast
  rw [momLoop_eq]
  rcases B6407TotalDegree.moments w s n with ⟨c1, c2, c3, c4⟩
  simp [momAdd]

private theorem source_moments_6409 :
    B6407TotalDegree.moments 1048575 1500 21601 = (31287301, 349490913550, 366467411499565750, 5285296373214380527375) := by
  rw [← momentsFast_eq]; decide +kernel

private theorem cofactor_moments_6409 :
    B6407TotalDegree.moments 1048575 1499 21596 = (31259702, 349096815244, 366054169904111502, 5278107628226921021119) := by
  rw [← momentsFast_eq]; decide +kernel

private theorem local_7500_1500 : rankKerD 7500 1500 = 76533753500 ∧ localMoment 7500 1500 = 422234716778875 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_7500_1499 : rankKerD 7500 1499 = 76487621750 ∧ localMoment 7500 1499 = 421952894158375 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_7499_1499 : rankKerD 7499 1499 = 76466253500 ∧ localMoment 7499 1499 = 421784221776625 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_7498_1499 : rankKerD 7498 1499 = 76444888249 ∧ localMoment 7498 1499 = 421615594373877 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_10125_1500 : rankKerD 10125 1500 = 143004168875 ∧ localMoment 10125 1500 = 1038538737606125 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_10122_1499 : rankKerD 10122 1499 = 142827993497 ∧ localMoment 10122 1499 = 1036924117390133 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_7650_1500 : rankKerD 7650 1500 = 79775002325 ∧ localMoment 7650 1500 = 448065617866325 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

private theorem local_7648_1499 : rankKerD 7648 1499 = 79683189724 ∧ localMoment 7648 1499 = 447415651830827 := by
  rw [← B6401IntSmallCerts.rankKerDFast_eq, ← localMomentFast_eq]; decide +kernel

/-! ### Part 2: Profile, Surplus, and Exact Endpoint Algebra -/

noncomputable def weight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(7500*A+150*(regular f).card+2625*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  7500+(if i∈regular f then 150 else 0)+(if i∈three f then 2625 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 150 else 0

def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 900000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 1500 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7650 1500 150 21600 (T+1500*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 1499 q (T-H) 21595) <
    Fintype.card (TotalSlots wY (weight f) 1500 q T 21600)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1499 q (T-H))

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1500 : ℤ)*(T+1) - q*(localMoment m 1500) -
    ((rankKerD (m-k) 1499 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (m-k) 1499))

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := localCost q T H 7500 2
  2097152*c+(n₀:ℤ)*(localCost q T H 7500 0-c)+
    n₁*(localCost q T H 7500 1-c)+n₃*(localCost q T H 10125 3-c)+
    nᵣ*(localCost q T H 7650 2-c)

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 900000000*q
  ((W+1)*(((T:ℤ)+1)*31287301-q*349490913550) -
    (((T:ℤ)+1)*366467411499565750-q*5285296373214380527375)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*31259702-q*349096815244) -
    (((T:ℤ)-H+1)*366054169904111502-q*5278107628226921021119)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 7650 1500 150 21600)*(T+1500*H+1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper then
      -155128134432460375120802+28133381484056378*WF+76919707457142726*n₀+38457196468629726*n₁-26751694171285056*n₃+83589924800*nₑ
    else
      -155128375441733959476442+28133382578145948*WF+76919686781755546*n₀+38457174297465046*n₁-26752814990892446*n₃+59923192550*nₑ
  else if upper then
      -310256268692554844977350+56266762936853054*WF+153839414828818450*n₀+76914392894528950*n₁-53503388312844608*n₃+167179849600*nₑ
    else
      -310256750711102013688630+56266765125032194*WF+153839373478044090*n₀+76914348552199590*n₁-53505629952059388*n₃+119846385100*nₑ

attribute [local irreducible] rankKerD localMoment

private theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(7500*1482188+150*(nᵣ:ℤ)+2625*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 40 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_7500_1500,local_7500_1499,local_7499_1499,local_7498_1499,
      local_10125_1500,local_10122_1499,local_7650_1500,local_7648_1499] <;>
    linarith only [part]

private theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (qp : 0<q) (lo : 5*q≤H) (hi : H≤40*q)
    (p : 0<exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<exactMargin q W WF (40*q) n₀ n₁ n₃ nᵣ) :
    0<exactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have lin : 35*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ =
      (40*(q:ℤ)-H)*exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
        ((H:ℤ)-5*q)*exactMargin q W WF (40*q) n₀ n₁ n₃ nᵣ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast
    ring
  by_contra! n
  have left : 35*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤40*(q:ℤ)-H := by omega
  have either : 0<(H:ℤ)-5*q ∨ 0<40*(q:ℤ)-H := by omega
  rcases either with a|a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J→ℕ) :
    (∑ i : J,((f i:ℤ)-(g i:ℤ))) = (((∑ i : J,f i):ℕ):ℤ)-(((∑ i : J,g i):ℕ):ℤ) := by
  simp only [Finset.sum_sub_distrib,Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv≤2*V) (hi : 2*C≤lc)
    (b : (lc:ℤ)+2*((P:ℤ)-A+R)<lv) : P+R+C<V+A := by omega

private theorem surplus_of_linear_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q)
    (sourceRoom : wY*21600≤weight f) (cofactorRoom : wY*21595≤weight f-f.WF)
    (budget : let T := 900000000*q
              let H := mixed q f.F
      (linearDimension wY (weight f-f.WF) 1499 q (T-H) 21595 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(feeRows 7650 1500 150 21600)*(T+1500*H+1)) <
        (linearDimension wY (weight f) 1500 q T 21600 1 : ℤ)) :
    Surplus f := by
  classical
  let H := mixed q f.F
  let T := 900000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have depth (i : I) : primaryDepth f i≤10275 := by
    unfold primaryDepth
    split_ifs <;> decide
  have room1 (i : I) : q*(1500+2*primaryDepth f i)≤T+1 := by
    have bb := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 1500)
    rcases hq with rfl|rfl <;> dsimp [T] at * <;> omega
  have room2 (i : I) : q*(1499+2*(primaryDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (primaryDepth f i) (f.k i)).trans (depth i)
    have bb := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1499)
    rcases hq with rfl|rfl <;> dsimp [T,H] at * <;> omega
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 1500 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i-f.k i) 1499 q (T-H)) := by
    have a := seeds_exact (primaryDepth f i) 1500 q T (room1 i)
    have bb := seeds_exact (primaryDepth f i-f.k i) 1499 q (T-H) (room2 i)
    unfold localCost
    zify [hT] at a bb
    omega
  have low := (linearDimension_bounds wY (weight f) 1500 q T 21600 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (weight f-f.WF) 1499 q (T-H) 21595 (by decide) cofactorRoom).2
  dsimp only at budget
  change (linearDimension wY (weight f-f.WF) 1499 q (T-H) 21595 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(feeRows 7650 1500 150 21600)*(T+1500*H+1)) <
        (linearDimension wY (weight f) 1500 q T 21600 1 : ℤ) at budget
  simp only [local_eq] at budget
  rw [sum_int_sub] at budget
  unfold Surplus
  change (∑ i,Fintype.card (Seeds (primaryDepth f i) 1500 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7650 1500 150 21600 (T+1500*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 1499 q (T-H) 21595) <
    Fintype.card (TotalSlots wY (weight f) 1500 q T 21600)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1499 q (T-H))
  rw [B6402RegularSystem.card_tests 7650 1500 150 21600 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 7650 1500 150 21600*(T+1500*H+1)):ℕ):ℤ)) < _
  push_cast
  rw [←mul_assoc ((regular f).card:ℤ)]
  push_cast at budget
  exact budget

private theorem sum_ite_card_local {J : Type} [Fintype J] [DecidableEq J]
    (p : J → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i : J, if p i then c else 0) = ((Finset.univ.filter p).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_ite_mem_card_local {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset J) (c : ℤ) :
    (∑ i : J, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private theorem local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := localCost q T H 7500 2
  have p (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      c+(if f.k i=0 then localCost q T H 7500 0-c else 0)+
      (if f.k i=1 then localCost q T H 7500 1-c else 0)+
      (if f.k i=3 then localCost q T H 10125 3-c else 0)+
      (if i∈regular f then localCost q T H 7650 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;>
      simp [primaryDepth,regular,three,k,c] <;>
      split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib]
  rw [sum_ite_mem_card_local (regular f),sum_ite_card_local,sum_ite_card_local,sum_ite_card_local,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card]
  rfl

private theorem source_linear_eq (W q T : ℕ) (h : 1048575*21600≤W) (r : q*21600≤T+1) :
    (linearDimension 1048575 W 1500 q T 21600 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*31287301-q*349490913550)-
        (((T:ℤ)+1)*366467411499565750-q*5285296373214380527375) := by
  have ss := B6407TotalDegree.dimension_eq_moments 1048575 W 1500 q T 21600 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments_6409] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*21595≤W-WF) (r : q*21595≤T-H+1) :
    (linearDimension 1048575 (W-WF) 1499 q (T-H) 21595 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*31259702-q*349096815244)-
        (((T:ℤ)-H+1)*366054169904111502-q*5278107628226921021119) := by
  have cs := B6407TotalDegree.dimension_eq_moments 1048575 (W-WF) 1499 q (T-H) 21595 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments_6409] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤40*q) : q*21595≤900000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

private theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*21600≤weight f) (cofactorRoom : wY*21595≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 900000000*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*21595).trans cofactorRoom
    omega
  have rt : q*21600≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*21595≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 1499 q (T-H) 21595 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 7650 1500 150 21600)*(T+1500*H+1)) <
    (linearDimension 1048575 W 1500 q T 21600 1:ℤ)
  rw [se,ce]
  unfold exactMargin at pos
  dsimp only [T,H,W] at pos ⊢
  linarith only [pos]

/-! ### Part 3: Eligibility, Cleared Capture, and Family Payment -/

def Pass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY*21600≤weight f ∧ wY*21595≤weight f-f.WF ∧
    ∀ qp : ℕ, qp=1 ∨ qp=2 → ∀ upper : Bool,
      0<encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (B6407H16Total.exceptionalCount f)

def Failed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0≤212745599-300*(n₀+n₁+nₑ)+4950*n₃ ∧
  0≤217988474-WF-300*(n₀+n₁+nₑ)+4950*n₃ ∧
  (∀ qp : ℕ,qp=1 ∨ qp=2 → ∀ upper : Bool,0<encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem weight_int_aux (reg n3 : ℕ) :
    ((2*(7500*1482188+150*reg+2625*n3)-1:ℕ):ℤ)=
      2*(7500*1482188+150*(reg:ℤ)+2625*(n3:ℤ))-1 := by
  have ap : 1≤2*(7500*1482188+150*reg+2625*n3) := by omega
  rw [Nat.cast_sub ap]
  push_cast <;> rfl

private theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(7500*1482188+150*((regular f).card:ℤ)+2625*(count f.k 3:ℤ))-1 :=
  weight_int_aux (regular f).card (three f).card

private theorem exceptional_part {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+B6407H16Total.exceptionalCount f=2097152 := by
  classical
  obtain ⟨a,bb,c,e⟩ := same_counts d cap
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := d.D.n_sum_eq_N
  rw [a,bb,c,e] at part
  change count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 at part
  unfold B6407H16Total.exceptionalCount
  omega

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ)
    (part : n₀+n₁+n₃+nr+ne=2097152) :
    let W := 2*(7500*1482188+150*nr+2625*n₃)-1
    (wY*21600≤W ∧ wY*21595≤W-WF) ↔
      (0≤212745599-300*((n₀:ℤ)+n₁+ne)+4950*n₃ ∧
       0≤217988474-(WF:ℤ)-300*((n₀:ℤ)+n₁+ne)+4950*n₃) := by
  dsimp only
  change (1048575*21600≤_ ∧ 1048575*21595≤_) ↔ _
  omega

theorem failed_at_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨a,bb,_,e⟩ := same_counts d kcap
  have part := exceptional_part d kcap
  rw [d.weight,a,bb,e,←B6407H16Total.exceptional_eq_native d]
  intro h
  apply failed
  have room := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (B6407H16Total.exceptionalCount f) part).mpr ⟨h.1,h.2.1⟩
  exact ⟨room.1,room.2,h.2.2⟩

attribute [local irreducible] exactMargin encodedMargin Surplus

private theorem endpoint_bridge (q W WF H n0 n1 n3 nr ne : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤40*q) (part : n0+n1+n3+nr+ne=2097152)
    (weight : (W:ℤ)=2*(7500*1482188+150*(nr:ℤ)+2625*(n3:ℤ))-1)
    (positive : ∀ upper : Bool,0<encodedMargin q upper WF n0 n1 n3 ne) :
    0<exactMargin q W WF H n0 n1 n3 nr := by
  have atEnd (upper : Bool) :
      0<exactMargin q W WF ((if upper then 40 else 5)*q) n0 n1 n3 nr := by
    rw [exact_endpoint q hq upper _ _ _ _ _ _ _ part weight]
    exact positive upper
  have qp : 0<q := by rcases hq with rfl|rfl <;> decide
  exact endpoint_positive q W WF H n0 n1 n3 nr qp lo hi (atEnd false) (atEnd true)

private theorem surplus_of_passes {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (ok : ¬Failed f) : Surplus f := by
  have passed : Pass f := Classical.not_not.mp ok
  obtain ⟨src,cof,positive⟩ := passed
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  apply surplus_of_exact_margin hq f window.height.le cap src cof
  exact endpoint_bridge q (weight f) f.WF (mixed q f.F) (count f.k 0) (count f.k 1)
    (count f.k 3) (regular f).card (B6407H16Total.exceptionalCount f) hq
    (B6407H16Total.mixed_lower f) window.height.le (exceptional_part d cap) (weight_int f)
    (positive q hq)

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primaryDepth f i=7650 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by (simp only [primaryDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem tests_const {R : Type} [Fintype R] (mm : R→ℕ) (ss JJ T : ℕ)
    (h : ∀ i,mm i=7650) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (mm i) ss 150 JJ T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 7650 ss 150 JJ T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem capturing_equation_cleared {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤27600 ∧
      E.card≤2097152*(40*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤900060000*q) ∧
      weightedSupportDegree Q wY+2*150*(regular f).card≤weight f+1500*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) 1500≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*150 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let H := mixed q f.F
  let T := 900000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (primaryDepth f i) 1500 q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 1500 150 21600 (T+1500*H)))+
        Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) 1499 q (T-H) 21595) <
      Fintype.card (TotalSlots wY (weight f) 1500 q T 21600)+
        (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 1499 q (T-H))) := by
    have eq := tests_const (fun r : R => primaryDepth f (reg r)) 1500 21600 (T+1500*H) (fun r => (facts r).2.2)
    rw [eq,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    unfold Surplus at surplus
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 150=150 := by
    obtain ⟨r,hr⟩ := onto i hi
    exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : missDepth f i≠0) :
      ∃ r : R,reg r=i ∧ 150=missDepth f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh
      exact ⟨r,hr,by simp only [missDepth,ite_eq_left hh]⟩
    · exact (hi (by simp only [missDepth,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=weight f) (WF:=f.WF) (s:=1500) (q:=q) (T:=T) (H:=H) (J:=21600)
    (by decide) (by decide) hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (primaryDepth f) (missDepth f)
    reg (fun _ => 150) marks (regular f) (three f) 7500 150 2625 A
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*(40*q) := (ec.trans (Nat.mul_le_mul_right H r)).trans (Nat.mul_le_mul_left _ height)
  refine ⟨Q,E,proper,qcap,exc,?_,wt,ordQ,fun z P Az safe => cap z safe P Az⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1500 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

private def witness6409 (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,147,121303248,15319,2665,430948,1864365851,1241512466,0,0⟩
  else ⟨true,147,121303248,15319,2665,430948,1864365851,1862268699,0,0⟩

private theorem price_6409 {q : ℕ} (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 7500 27600 29035123499 31456500 q (900060000*q)
      (1700000000000000000*q) (witness6409 q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (7500+r+t) k 1500≤l+2*r) :
    (2*7500:ℤ)+2*t+1500*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_aux (d r t wf wfCap wpCap cA : ℕ) (hc : 1≤cA)
    (hi : wf≤wfCap) (ht : t≤12258)
    (wt : d+2*150*r≤2*(cA+150*r+2625*t)-1+1500*wf)
    (room : 2*(cA+2625*12258)-1+1500*wfCap≤wpCap) : d≤wpCap := by
  omega

private theorem cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (wt : weightedSupportDegree Q wY+2*150*(regular f).card≤weight f+1500*(f.WF-(wY-1))) :
    weightedSupportDegree Q wY≤29035123499 :=
  cleaned_weight_aux (weightedSupportDegree Q wY) (regular f).card (three f).card
    (f.WF-(wY-1)) (5540540-(wY-1)) 29035123499 (7500*A) (by norm_num [A])
    (Nat.sub_le_sub_right hi _) n3 wt (by norm_num [A, wY])

private theorem sum_ite_inter_card_local {J : Type} [DecidableEq J]
    (A S : Finset J) (hSA : S ⊆ A) (c : ℤ) :
    (∑ i ∈ A, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA,
    Finset.sum_const, nsmul_eq_mul]

private theorem cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I}
    (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*150*(regular f).card≤weight f+1500*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (primaryDepth f i) (f.k i) 1500≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*150 else 0))
    (gap : G_val f.WF f.k Az≤(20971:ℤ)) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(7500:ℤ)*((Az.card:ℤ)-A)≤(31456500:ℕ) := by
  classical
  have site (i : I) :
      (2*7500:ℤ)+(if i∈three f then (2*2625:ℤ) else 0)+1500*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i∈regular f then 150 else 0)
      (if i∈three f then 2625 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_ite_inter_card_local Az (three f) forced,
    Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (B6409Band1b.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold B6402ResidualGap.charge
    rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*150*(regular f).card≤
      2*(7500*A+150*(regular f).card+2625*(three f).card)-1+1500*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold weight at h
    have hA : 1≤A := by decide
    have hpos : 1≤2*(7500*A+150*(regular f).card+2625*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤20971 := cg ▸ gap
  push_cast at sumL hG ⊢
  linarith only [wI,sumL,hG]

private theorem paid_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(40*q)+1700000000000000000*q≤
      5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q := by
  unfold escapeReserve
  omega

private theorem payment_of_surplus {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤40*q)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤12258)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (surplus : Surplus f) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) := by
  classical
  obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := capturing_equation_cleared hq f height surplus
  have qw : weightedSupportDegree Q wY≤29035123499 := cleaned_weight hi n3 wt
  have forced (z : K) (hz : z∈S) : three f⊆Az z := by
    obtain ⟨d⟩ := native z hz
    intro i hi'
    rw [←d.fitSet]
    apply d.forcedFits i
    rw [d.orders]
    exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z∈S\E,BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    intro z hz
    obtain ⟨d⟩ := native z (Finset.mem_sdiff.mp hz).1
    have pd : (P z).natDegree≤wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    have many : A≤(Az z).card := d.fitSet ▸ d.D.hAz_card
    exact cap z (P z) (Az z) (Finset.mem_sdiff.mp hz).2 pd root fit many (forced z (Finset.mem_sdiff.mp hz).1)
  have deficit (z : K) (hz : z∈S\E) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(7500:ℤ)*((Az z).card-(A:ℤ))≤31456500 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) wt ordQ (by have g := gap z hzS; omega)
  let cost := 1700000000000000000*q
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az cost :=
    SliceTicket.lineOrder Q 7500 27600 (900060000*q) 29035123499 31456500 (witness6409 q)
      (price_6409 hq) proper qcap upper qw roots deficit
  refine ⟨E,1,fun _ => S\E,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right exc _).trans (paid_room f)

private theorem pay_or_fail {pay fails : Prop} (h : ¬fails → pay) : pay ∨ fails :=
  (Classical.em fails).elim Or.inr (fun n => Or.inl (h n))

theorem either_payment_or_failed_with_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) ∨ Failed f := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have n3 : (three f).card≤12258 := by
    change count f.k 3≤12258
    rw [←(same_counts d cap).2.2.2]
    exact low.n3Cap
  exact pay_or_fail (pay:=FamilyPayment u₀ u₁ q S P Az
    (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q)) (fails:=Failed f)
    (fun ok => payment_of_surplus hq f window.height.le cap hi n3 S P Az native gap (surplus_of_passes hq f window d low ok))

end ProximityPrize.SubmissionBinaryLower.B6409H16Total
