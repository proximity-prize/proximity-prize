import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6402FilteredJets B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear B6407Table4Common
open B6407HybridP64 (A linePow arklibBoundPowQ BadOn6407)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
open B6407MixedTotal (regular three regular_capture_cleared)
open B6407H16Moments (source_moments_mid cofactor_moments_mid)
open B6407H16Total (exceptionalCount nativeExceptional exceptional_eq_native mixed_lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def weight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(14000*A+200*(regular f).card+4900*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  14000+(if i∈regular f then 200 else 0)+(if i∈three f then 4900 else 0)

def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 1480000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 2450 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 14200 2450 200 40250 (T+2450*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 2449 q (T-H) 40245) <
    Fintype.card (TotalSlots wY (weight f) 2450 q T 40250)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2449 q (T-H))

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2450 : ℤ)*(T+1) - q*(localMoment m 2450) -
    ((rankKerD (m-k) 2449 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (m-k) 2449))

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J→ℕ) :
    (∑ i : J,((f i:ℤ)-(g i:ℤ))) = (((∑ i : J,f i):ℕ):ℤ)-(((∑ i : J,g i):ℕ):ℤ) := by
  simp only [Finset.sum_sub_distrib,Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv≤2*V) (hi : 2*C≤lc)
    (b : (lc:ℤ)+2*((P:ℤ)-A+R)<lv) : P+R+C<V+A := by omega

theorem surplus_of_linear_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q)
    (sourceRoom : wY*40250≤weight f) (cofactorRoom : wY*40245≤weight f-f.WF)
    (budget : let T := 1480000000*q
              let H := mixed q f.F
      (linearDimension wY (weight f-f.WF) 2449 q (T-H) 40245 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(B6407TotalDegree.feeRows 14200 2450 200 40250)*(T+2450*H+1)) <
        (linearDimension wY (weight f) 2450 q T 40250 1 : ℤ)) :
    Surplus f := by
  classical
  let T := 1480000000*q
  let H := mixed q f.F
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have seedRoom (i : I) : q*(2450+2*primaryDepth f i)≤T+1 ∧
      q*(2449+2*(primaryDepth f i-f.k i))≤T-H+1 := by
    have cap : primaryDepth f i≤19100 := by
      unfold primaryDepth; split_ifs <;> decide
    have sub : primaryDepth f i-f.k i≤19100 := (Nat.sub_le _ _).trans cap
    rcases hq with rfl|rfl <;> omega
  have seedEq (i : I) :
      ((Fintype.card (Seeds (primaryDepth f i) 2450 q T):ℤ)-
        Fintype.card (Seeds (primaryDepth f i-f.k i) 2449 q (T-H))) =
      localCost q T H (primaryDepth f i) (f.k i) := by
    have a := seeds_exact (primaryDepth f i) 2450 q T (seedRoom i).1
    have b := seeds_exact (primaryDepth f i-f.k i) 2449 q (T-H) (seedRoom i).2
    unfold localCost
    zify [hT] at a b
    omega
  have sumSeed :
      (((∑ i,Fintype.card (Seeds (primaryDepth f i) 2450 q T)):ℕ):ℤ)-
        ((∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2449 q (T-H))):ℕ) =
      ∑ i,localCost q T H (primaryDepth f i) (f.k i) := by
    rw [←sum_int_sub]
    exact Finset.sum_congr rfl (fun i _ => seedEq i)
  have low := (linearDimension_bounds wY (weight f) 2450 q T 40250 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (weight f-f.WF) 2449 q (T-H) 40245 (by decide) cofactorRoom).2
  dsimp only [T,H] at sumSeed budget ⊢
  unfold Surplus
  change (∑ i,Fintype.card (Seeds (primaryDepth f i) 2450 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 14200 2450 200 40250 (T+2450*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 2449 q (T-H) 40245) <
    Fintype.card (TotalSlots wY (weight f) 2450 q T 40250)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2449 q (T-H))
  rw [B6402RegularSystem.card_tests 14200 2450 200 40250 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  rw [←sumSeed] at budget
  change _+2*(_- _+(((regular f).card*(feeRows 14200 2450 200 40250*(T+2450*H+1)):ℕ):ℤ)) < _
  push_cast
  rw [←mul_assoc ((regular f).card:ℤ)]
  push_cast at budget
  exact budget

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  2097152*localCost q T H 14000 2 +
    n₀*(localCost q T H 14000 0-localCost q T H 14000 2) +
    n₁*(localCost q T H 14000 1-localCost q T H 14000 2) +
    n₃*(localCost q T H 18900 3-localCost q T H 14000 2) +
    nᵣ*(localCost q T H 14200 2-localCost q T H 14000 2)

theorem local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := localCost q T H 14000 2
  have site (i : I) :
      localCost q T H (primaryDepth f i) (f.k i) =
        c + (if f.k i=0 then localCost q T H 14000 0-c else 0) +
            (if f.k i=1 then localCost q T H 14000 1-c else 0) +
            (if i∈three f then localCost q T H 18900 3-c else 0) +
            (if i∈regular f then localCost q T H 14200 2-c else 0) := by
    have hk : f.k i=0 ∨ f.k i=1 ∨ f.k i=2 ∨ f.k i=3 := by have := cap i; omega
    rcases hk with h0|h1|h2|h3
    · have nr : i∉regular f := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
      have nt : i∉three f := fun h => by have := (Finset.mem_filter.mp h).2; omega
      simp [primaryDepth,h0,nr,nt]
    · have nr : i∉regular f := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
      have nt : i∉three f := fun h => by have := (Finset.mem_filter.mp h).2; omega
      simp [primaryDepth,h1,nr,nt]
    · have nt : i∉three f := fun h => by have := (Finset.mem_filter.mp h).2; omega
      by_cases hr : i∈regular f
      · simp [primaryDepth,h2,hr,nt]
      · simp [primaryDepth,h2,hr,nt,c]
    · have nr : i∉regular f := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
      have ht : i∈three f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩
      simp [primaryDepth,h3,nr,ht]
  have hsum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun i _ => site i)
  rw [hsum]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,Nat.cast_id]
  unfold groupedLocalCost count three
  dsimp only [c]
  rw [show (B6401Params.N : ℤ) = 2097152 from rfl]
  ring

private theorem local_14000_2450 : rankKerD 14000 2450 = 440748677425 ∧ localMoment 14000 2450 = 4484323369612100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_14000_2449 : rankKerD 14000 2449 = 440583963400 ∧ localMoment 14000 2449 = 4482491553967700 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_13999_2449 : rankKerD 13999 2449 = 440518377425 ∧ localMoment 13999 2449 = 4481531415553675 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_13998_2449 : rankKerD 13998 2449 = 440452796349 ∧ localMoment 13998 2449 = 4480571414301852 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_18900_2450 : rankKerD 18900 2450 = 821093662375 ∧ localMoment 18900 2450 = 11030879863401300 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_18897_2449 : rankKerD 18897 2449 = 820510979922 ∧ localMoment 18897 2449 = 11021127431999133 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_14200_2450 : rankKerD 14200 2450 = 453969492525 ∧ localMoment 14200 2450 = 4679200799113700 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_14198_2449 : rankKerD 14198 2449 = 453666501649 ∧ localMoment 14198 2449 = 4675314061179452 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 1480000000*q
  ((W+1)*(((T:ℤ)+1)*95633826-q*1982581384700) -
    (((T:ℤ)+1)*2078885159560529600-q*55849888871527897554275)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*95583777-q*1981281394744) -
    (((T:ℤ)-H+1)*2077522022700005677-q*55806298042339638668369)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 14200 2450 200 40250)*(T+2450*H+1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper then
      -780365004977097170823930+141461998451141117*WF+388251112662832190*n₀+194118560975058890*n₁-123002535598669684*n₃+510051912800*nₑ
    else
      -780368760671932901605542+141462008296270148*WF+388250892081565296*n₀+194118326883081146*n₁-123020973479036846*n₃+262450233400*nₑ
  else if upper then
      -1560730009426914747365056+282923996806698457*WF+776502225063330278*n₀+388237121818955628*n₁-246005071114216814*n₃+1020103825600*nₑ
    else
      -1560737520816586208928280+282924016496956519*WF+776501783900796490*n₀+388236653635000140*n₁-246041946874951138*n₃+524900466800*nₑ

attribute [local irreducible] rankKerD localMoment

theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(14000*1482028+200*(nᵣ:ℤ)+4900*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 108 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_14000_2450.1, local_14000_2450.2, local_14000_2449.1, local_14000_2449.2, local_13999_2449.1, local_13999_2449.2, local_13998_2449.1, local_13998_2449.2, local_18900_2450.1, local_18900_2450.2, local_18897_2449.1, local_18897_2449.2, local_14200_2450.1, local_14200_2450.2, local_14198_2449.1, local_14198_2449.2,part] <;>
    ring

theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤108*q)
    (p : 0<exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<exactMargin q W WF (108*q) n₀ n₁ n₃ nᵣ) :
    0<exactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (103*(q:ℤ))*exactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((108*(q:ℤ))-H)*exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*exactMargin q W WF (108*q) n₀ n₁ n₃ nᵣ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast
    ring
  by_contra! n
  have left : 103*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤108*(q:ℤ)-H := by omega
  have either : 0<(H:ℤ)-5*q ∨ 0<108*(q:ℤ)-H := by omega
  rcases either with a|a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem source_linear_eq (W q T : ℕ) (h : 1048575*40250≤W) (r : q*40250≤T+1) :
    (linearDimension 1048575 W 2450 q T 40250 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*95633826-q*1982581384700)-
        (((T:ℤ)+1)*2078885159560529600-q*55849888871527897554275) := by
  have ss := dimension_eq_moments 1048575 W 2450 q T 40250 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments_mid] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*40245≤W-WF) (r : q*40245≤T-H+1) :
    (linearDimension 1048575 (W-WF) 2449 q (T-H) 40245 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*95583777-q*1981281394744)-
        (((T:ℤ)-H+1)*2077522022700005677-q*55806298042339638668369) := by
  have cs := dimension_eq_moments 1048575 (W-WF) 2449 q (T-H) 40245 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments_mid] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤108*q) : q*40245≤1480000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*40250≤weight f) (cofactorRoom : wY*40245≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 1480000000*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*40245).trans cofactorRoom
    omega
  have rt : q*40250≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*40245≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 2449 q (T-H) 40245 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 14200 2450 200 40250)*(T+2450*H+1)) <
    (linearDimension 1048575 W 2450 q T 40250 1:ℤ)
  rw [se,ce]
  unfold exactMargin at pos
  dsimp only [T,H,W] at pos ⊢
  linarith only [pos]

def Pass {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY*40250≤weight f ∧ wY*40245≤weight f-f.WF ∧
    ∀ qp : ℕ, qp=1 ∨ qp=2 → ∀ upper : Bool,
      0<encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

private theorem weight_int_aux (reg n3 : ℕ) :
    ((2*(14000*1482028+200*reg+4900*n3)-1:ℕ):ℤ)=
      2*(14000*1482028+200*(reg:ℤ)+4900*(n3:ℤ))-1 := by
  have ap : 1≤2*(14000*1482028+200*reg+4900*n3) := by omega
  rw [Nat.cast_sub ap]
  push_cast; rfl

theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(14000*1482028+200*((regular f).card:ℤ)+4900*(count f.k 3:ℤ))-1 :=
  weight_int_aux (regular f).card (three f).card

private theorem exceptional_part {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
  classical
  obtain ⟨a,b,c,e⟩ := same_counts d cap
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := d.D.n_sum_eq_N
  rw [a,b,c,e] at part
  change count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 at part
  unfold exceptionalCount
  omega

attribute [local irreducible] exactMargin encodedMargin

theorem endpoint_bridge (q W WF H n0 n1 n3 nr ne : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤108*q) (part : n0+n1+n3+nr+ne=2097152)
    (weight : (W:ℤ)=2*(14000*1482028+200*(nr:ℤ)+4900*(n3:ℤ))-1)
    (positive : ∀ upper : Bool,0<encodedMargin q upper WF n0 n1 n3 ne) :
    0<exactMargin q W WF H n0 n1 n3 nr := by
  have atEnd (upper : Bool) :
      0<exactMargin q W WF ((if upper then 108 else 5)*q) n0 n1 n3 nr := by
    rw [exact_endpoint q hq upper _ _ _ _ _ _ _ part weight]
    exact positive upper
  have qp : 0<q := by rcases hq with rfl|rfl <;> decide
  exact endpoint_positive q W WF H n0 n1 n3 nr qp lo hi (atEnd false) (atEnd true)

theorem surplus_of_passes {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (ok : ¬Failed f) : Surplus f := by
  have passed : Pass f := Classical.not_not.mp ok
  obtain ⟨src,cof,positive⟩ := passed
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have h108 : mixed q f.F ≤ 108 * q := window.height.le.trans (by omega)
  have pos := endpoint_bridge q (weight f) f.WF (mixed q f.F)
    (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) hq
    (mixed_lower f) h108 (exceptional_part d cap) (weight_int f) (positive q hq)
  exact surplus_of_exact_margin hq f h108 cap src cof pos

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 200 else 0

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primaryDepth f i=14200 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by simp only [primaryDepth,ite_eq_left h,ite_eq_right nt]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=14200) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 200 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 14200 s 200 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem model_equation_cleared {u₀ u₁ : I→K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J T H : ℕ) (hs : 1≤s) (hT : H≤T) (height : mixed q f.F≤H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
      (regular f).card*Fintype.card (B6402RegularSystem.Tests 14200 s 200 J (T+s*H))+
      Fintype.card (TotalSlots wY (weight f-f.WF) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
      ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤2097152*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q wY+2*200*(regular f).card≤weight f+s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*200 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) s 200 J (T+s*H)))+
        Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
        (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) := by
    have eq := tests_const (fun r : R => primaryDepth f (reg r)) s J (T+s*H) (fun r => (facts r).2.2)
    rw [eq,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 200=200 := by
    obtain ⟨r,hr⟩ := onto i hi
    exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : missDepth f i≠0) :
      ∃ r : R,reg r=i ∧ 200=missDepth f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh
      exact ⟨r,hr,by simp only [missDepth,ite_eq_left hh]⟩
    · exact (hi (by simp only [missDepth,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=weight f) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (primaryDepth f) (missDepth f)
    reg (fun _ => 200) marks (regular f) (three f) 14000 200 4900 A
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*H := ec.trans (Nat.mul_le_mul_right H r)
  refine ⟨Q,E,proper,qcap,exc,sc,wt,ordQ,?_⟩
  intro z P Az safe
  exact cap z safe P Az

private theorem capturing_equation_cleared {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤50050 ∧
      E.card≤2097152*(108*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤1480264600*q) ∧
      weightedSupportDegree Q wY+2*200*(regular f).card≤weight f+2450*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) 2450≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*200 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  let H := mixed q f.F
  let T := 1480000000*q
  have ht : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨Q,E,n,d,loss,sc,wt,ordQ,cap⟩ := model_equation_cleared f 2450 40250 T H (by decide) ht le_rfl surplus
  refine ⟨Q,E,n,d,loss.trans (Nat.mul_le_mul_left _ height),?_,wt,ordQ,cap⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2450 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

private def witnessNative (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true,325,11231507252,300,378,433075,3301619702,11231708087*q,0,0⟩

private theorem price_native {q : ℕ} (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 14000 50050 52647856099 56347550 q (1480264600*q)
      (4920000000000000000*q) (witnessNative q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (14000+r+t) k 2450≤l+2*r) :
    (2*14000:ℤ)+2*t+2450*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_aux (d r t wf wfCap wpCap cA : ℕ) (hc : 1≤cA)
    (hi : wf≤wfCap) (ht : t≤14873)
    (wt : d+2*200*r≤2*(cA+200*r+4900*t)-1+2450*wf)
    (room : 2*(cA+4900*14873)-1+2450*wfCap≤wpCap) : d≤wpCap := by
  omega

theorem cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {WFcap WPcap : ℕ}
    (hi : f.WF≤WFcap) (n3 : (three f).card≤14873)
    (wt : weightedSupportDegree Q wY+2*200*(regular f).card≤weight f+2450*(f.WF-(wY-1)))
    (room : 2*(14000*A+4900*14873)-1+2450*(WFcap-(wY-1))≤WPcap) :
    weightedSupportDegree Q wY≤WPcap :=
  cleaned_weight_aux (weightedSupportDegree Q wY) (regular f).card (three f).card
    (f.WF-(wY-1)) (WFcap-(wY-1)) WPcap (14000*A) (by norm_num [A])
    (Nat.sub_le_sub_right hi _) n3 wt room

theorem cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} {gapMax : ℕ}
    (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*200*(regular f).card≤weight f+2450*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2450≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*200 else 0))
    (gap : G_val f.WF f.k Az≤(gapMax:ℤ)) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(14000:ℤ)*((Az.card:ℤ)-A)≤(2450*gapMax:ℕ) := by
  classical
  have site (i : I) :
      (2*14000:ℤ)+(if i∈three f then (2*4900:ℤ) else 0)+2450*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i∈regular f then 200 else 0)
      (if i∈three f then 4900 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold B6402ResidualGap.charge
    rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*200*(regular f).card≤
      2*(14000*A+200*(regular f).card+4900*(three f).card)-1+2450*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold weight at h
    have hA : 1≤A := by decide
    have hpos : 1≤2*(14000*A+200*(regular f).card+4900*(three f).card) := by omega
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤gapMax := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

theorem payment_of_surplus_with_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤14873)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<23000)
    (capBudget : ℕ) (room : 2097152*(108*q)+4920000000000000000*q≤capBudget)
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az capBudget := by
  classical
  obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := capturing_equation_cleared hq f height surplus
  let cost := 4920000000000000000*q
  have qw : weightedSupportDegree Q wY≤52647856099 := cleaned_weight hi n3 wt (by norm_num [A, wY])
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
        2*(14000:ℤ)*((Az z).card-(A:ℤ))≤56347550 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z)≤(22999:ℕ) := by have := gap z hzS; omega
    exact cleaned_deficit kcap (forced z hzS) wt ordQ hg
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az cost :=
    SliceTicket.lineOrder Q 14000 50050 (1480264600*q) 52647856099 56347550 (witnessNative q)
      (price_native hq) proper qcap upper qw roots deficit
  refine ⟨E,1,fun _ => S\E,fun _ => cost,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right exc _).trans room

private theorem paid_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(108*q)+4920000000000000000*q≤
      5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q := by
  unfold escapeReserve
  omega

theorem payment_with_denominator_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤108*q)
    (kcap : ∀ i,f.k i≤3) (hi : f.WF≤5540540) (n3 : (three f).card≤14873)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<23000)
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) :=
  payment_of_surplus_with_budget hq f height kcap hi n3 S P Az native gap _ (paid_room f) surplus

private theorem pay_or_fail {pay fails : Prop} (h : ¬fails → pay) : pay ∨ fails := by
  by_cases hf : fails
  · exact Or.inr hf
  · exact Or.inl (h hf)

theorem either_payment_or_failed_with_reserve {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<23000)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q) ∨ Failed f := by
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
  have n3 : (three f).card≤14873 := by
    change count f.k 3≤14873
    rw [←(same_counts d cap).2.2.2]
    exact low.n3Cap
  exact pay_or_fail (pay:=FamilyPayment u₀ u₁ q S P Az
    (5000000000000000000*q-500000000*q-escapeReserve q-2000000000*q)) (fails:=Failed f)
    (fun ok => payment_with_denominator_reserve hq f (window.height.le.trans (by omega)) cap hi n3 S P Az native gap (surplus_of_passes hq f window d low ok))

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0≤130501049-400*(n₀+n₁+nₑ)+9400*n₃ ∧
  0≤135743924-WF-400*(n₀+n₁+nₑ)+9400*n₃ ∧
  (∀ qp : ℕ,qp=1 ∨ qp=2 → ∀ upper : Bool,0<encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ)
    (part : n₀+n₁+n₃+nr+ne=2097152) :
    let W := 2*(14000*1482028+200*nr+4900*n₃)-1
    (wY*40250≤W ∧ wY*40245≤W-WF) ↔
      (0≤130501049-400*((n₀:ℤ)+n₁+ne)+9400*n₃ ∧
       0≤135743924-(WF:ℤ)-400*((n₀:ℤ)+n₁+ne)+9400*n₃) := by
  dsimp only
  change (1048575*40250≤_ ∧ 1048575*40245≤_) ↔ _
  omega

theorem failed_at_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨a,b,c,e⟩ := same_counts d kcap
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part : count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
    have p := d.D.n_sum_eq_N
    rw [a,b,c,e] at p
    change count f.k 0+count f.k 1+count f.k 2+count f.k 3=2097152 at p
    unfold exceptionalCount
    omega
  rw [d.weight,a,b,e,←exceptional_eq_native d]
  intro h
  apply failed
  have room := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (exceptionalCount f) part).mpr ⟨h.1,h.2.1⟩
  exact ⟨room.1,room.2,h.2.2⟩

end ProximityPrize.SubmissionBinaryLower.B6410H16Total
