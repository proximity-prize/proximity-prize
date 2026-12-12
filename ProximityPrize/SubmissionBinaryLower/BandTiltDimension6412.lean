import ProximityPrize.SubmissionBinaryLower.BandTiltCore6412
import ProximityPrize.SubmissionBinaryLower.BandTiltMoments6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open B6407TotalDegree (seeds_exact feeRows)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2599000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 896 : ℤ)*(T+1)-q*localMoment m 896-
    ((rankKerD (m-k) 895:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 895)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 2048 2
  let a := primaryCost q T H 2560 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 3072 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 1856 3-c)+nReg*(primaryCost q T H 2368 2-c)+
    nFin*(primaryCost q T H 2088 2-c)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card := by
  classical
  let c := primaryCost q T H 2048 2
  let a := primaryCost q T H 2560 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 3072 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 1856 3-c else 0)+
        (if i∈regular f then primaryCost q T H 2368 2-c else 0)+
        (if i∈B6407LabelAlphabet.exceptions f then primaryCost q T H 2088 2-c else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,B6407LabelAlphabet.exceptions,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(896+2*m)≤T+1) (c : q*(895+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 896 q T):ℤ)-Fintype.card (Seeds (m-k) 895 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 896 q T p
  have b := seeds_exact (m-k) 895 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 32500*q≤T)
    (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 896 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 895 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(896+2*m)≤T+1 ∧ q*(895+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 896 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 895 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤12000 := by
      have hh:=cap i
      interval_cases hki:f.k i <;> simp only [primary,hki] <;> split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 896 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 895 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (B6407LabelAlphabet.exceptions f).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

private def tailCoefficient (J i : ℕ) := (896+3*i+1)*(J+897+7*i)

private theorem tail_head : (∑ i∈Finset.range 40,2*(896+3*i+1))=76440 := by decide +kernel
private theorem tail_spectral (J : ℕ) :
    (∑ i∈Finset.range 40,tailCoefficient J i)=38220*J+39612300 := by
  have step (i : ℕ) : tailCoefficient J i = (896+3*i+1)*J+tailCoefficient 0 i := by
    unfold tailCoefficient
    ring
  have scale : (∑ i∈Finset.range 40,(896+3*i+1))=38220 := by decide +kernel
  have base : (∑ i∈Finset.range 40,tailCoefficient 0 i)=39612300 := by decide +kernel
  calc
    _ = ∑ i∈Finset.range 40,((896+3*i+1)*J+tailCoefficient 0 i) :=
      Finset.sum_congr rfl (fun i _ => step i)
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_mul,scale,base]

/-- The only tail rows in this plan are forty degree-two remainders. -/
theorem tail_debt_at (n J T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 896 (J+896) T H (fun _ => 40)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 896 (J+896) T H (fun _ => 40) (fun _ => 2))≤
      n*(76440*((T:ℤ)+1)+(38220*(J:ℤ)+39612300)*H) := by
  have rr : Fintype.card (ExceptionalRows (Fin n) 896 (J+896) T H (fun _ => 40)) =
      n*(∑ i : Fin 40,(testBox 896 (J+896) T H i.val).card) := by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have cc : Fintype.card (ExceptionalColumns (Fin n) 896 (J+896) T H (fun _ => 40) (fun _ => 2)) =
      n*(∑ i : Fin 40,(auxBox 896 (J+896) T H 2 i.val).card) := by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [rr,cc]
  simp only [Nat.cast_mul,Nat.cast_sum,←mul_sub,←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have eq (i : Fin 40) :
      (↑(testBox 896 (J+896) T H i.val).card:ℤ)-↑(auxBox 896 (J+896) T H 2 i.val).card≤
      ((2*(896+3*i.val+1):ℕ):ℤ)*((T:ℤ)+1)+tailCoefficient J i.val*H := by
    unfold testBox auxBox tailCoefficient
    rw [card_box,card_box]
    have h : H≤T+i.val*H := ht.trans (Nat.le_add_right ..)
    have w : 2≤J+896+5*i.val := by omega
    push_cast [Nat.cast_sub h,Nat.cast_sub w]
    nlinarith only [show (0:ℤ)≤(i:ℕ)*(H:ℤ) by positivity,show (0:ℤ)≤H by positivity]
  refine (Finset.sum_le_sum (fun i _ => eq i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,←Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*(896+3*i+1)) 40,
      Fin.sum_univ_eq_sum_range (tailCoefficient J) 40,tail_head,tail_spectral]
  push_cast
  exact le_rfl

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 896 6880 T H (fun _ => 40)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 896 6880 T H (fun _ => 40) (fun _ => 2))≤
      n*(76440*((T:ℤ)+1)+268320780*H) := by
  simpa only [show 5984+896=6880 by decide,show (38220*((5984:ℕ):ℤ)+39612300)=268320780 by decide] using tail_debt_at n 5984 T H _ht

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (t n₀ n₁ E f : ℤ) : ℤ := 7549956607-512*t-640*(n₀+n₁+E)+80*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 72000000*q
  (W+1)*((T+1)*5365553-q*18456161904-h*120088192)-
    (T+1)*19352667566059472+q*83739430770546071136+h*809958490917985248-
    tau*((T+1)*120088192-q*772437423744-h*53829682816)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 72000000*q
  (W-WF+2)*((T-H+1)*5355986-q*18409863850-h*119686784)-
    (T-H+1)*19304120591048040+q*83470324614941264630+h*806686363094553760-
    tau*((T-H+1)*119686784-q*769316876160-h*53589907840)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 72000000*q
  let c := primaryCost q T H 2048 2
  let a := primaryCost q T H 2560 1
  2097152*c+n₀*(primaryCost q T H 3072 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 1856 3-c)+nReg*(primaryCost q T H 2368 2-c)+
    f*(primaryCost q T H 2088 2-c)+
    nReg*788480*((T:ℤ)+896*H+1)+f*(76440*((T:ℤ)+1)+268320780*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight t n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(5984+896)+896*tau≤affineWeight t n₀ n₁ E f) ∧
  (1048575*(5984+896-5)+895*tau≤affineWeight t n₀ n₁ E f-(t+5242874)) ∧
  0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (40*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤40*q) (seed : h+5*q≤H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0<rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_,_,p₀,p₁,p₂⟩ := positive
  have eq : 35*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
      (40*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau+
      ((H:ℤ)-5*q-h)*rawMargin q (40*q) 0 t n₀ n₁ n₃ E f tau+
      h*rawMargin q (40*q) (35*q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0<q := by omega
  have a : 0≤40*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ)-5*q-h := by omega
  have c : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) bad
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have ap := mul_pos e p₀
    have bp := mul_nonneg b p₁.le
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_pos e p₁
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_nonneg b p₁.le
    have cp := mul_pos e p₂
    omega

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407BetaMarked (charge_identity)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5984
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (B6407LabelAlphabet.exceptions f).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f wf : ℕ) (hi : wf≤5528233) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ f wf:ℤ)=affineWeight ((wf:ℤ)-5242874) n₀ n₁ E f := by
  rw [weight_int6412 _ _ _ _ hi]
  unfold affineWeight
  omega
private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight ((WF:ℤ)-5242874) n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*6880+896*tau≤W ∧ 1048575*6875+895*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [←w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤40*q) (bound : h+5*q≤H) :
    q*6880+h*896≤auxSeed q+1 ∧
    q*6875+h*895≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 896 q (auxSeed q) 5984 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 895 q (auxSeed q-H) 5980 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
  classical
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
  unfold exceptionalCount
  omega

private theorem total_linear (W WF : ℤ) (q H h : ℕ)
    (t n₀ n₁ n₃ nReg E f tau : ℤ) (part : n₀+n₁+n₃+nReg+E=2097152)
    (ww : W=affineWeight t n₀ n₁ E f) (tw : WF=t+5242874) :
    sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f=
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg=2097152-n₀-n₁-n₃-E := by omega
  rw [ww,tw,rr]

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (wfHi : f.WF≤5528233) (height : mixed q f.F≤40*q)
    (cap : ∀ i,f.k i≤3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF:ℤ)-5242874
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₃ := count f.k 3
  let nR := (regular f).card
  let nF := (B6407LabelAlphabet.exceptions f).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight t n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF f.WF wfHi part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤40*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 896 q T 5984 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 895 q (T-H) 5980 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 2368 896 320 5984 (T+896*H)):ℤ)
      =788480*((T:ℤ)+896*H+1) := by
    rw [B6402RegularSystem.card_tests 2368 896 320 5984 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0≤t := by
    have wl := wfLo
    dsimp [t]
    omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau
    pass
  rw [←total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight
    (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
    show 896-1=895 by decide,show 5984-4=5980 by decide,
    show 5984+896=6880 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localRows2088_896 : rankKerD 2088 896=3191194100 ∧ localMoment 2088 896=5468279191272 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2086_895 : rankKerD 2086 895=3181626651 ∧ localMoment 2086 895=5446486622010 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows1853_895 : rankKerD 1853 895=2452963421 ∧ localMoment 1853 895=3825816193768 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows1856_896 : rankKerD 1856 896=2463912032 ∧ localMoment 1856 896=3848679495136 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2046_895 : rankKerD 2046 895=3049620991 ∧ localMoment 2046 895=5140676031650 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2048_896 : rankKerD 2048 896=3058915520 ∧ localMoment 2048 896=5161534104992 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2366_895 : rankKerD 2366 895=4185903071 ∧ localMoment 2366 895=7934746572130 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2368_896 : rankKerD 2368 896=4197470560 ∧ localMoment 2368 896=7963790065632 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2559_895 : rankKerD 2559 895=4959885760 ∧ localMoment 2559 895=10031964835040 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows2560_896 : rankKerD 2560 896=4968733120 ∧ localMoment 2560 896=10055004737440 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows3072_895 : rankKerD 3072 895=7341486208 ∧ localMoment 3072 895=17335549643552 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows3072_896 : rankKerD 3072 896=7348574912 ∧ localMoment 3072 896=17354999232928 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![-4406488702735139432+32944661093390*t+317607617152188*n₀+64392146265404*n₁+202671588607748*n₃+4808932704800*E-28898854287744*tau,
      -4386009267659187622+32848494364760*t+317316205711798*n₀+64267446856374*n₁+202842347848848*n₃+4804925739600*E-28903043325184*tau,
      -4399518839502892902+32851498558680*t+317325197250998*n₀+64276438395574*n₁+202842347848848*n₃+4812793336400*E-28894651201024*tau] corner
  else
    ![-8812977344994323370+65889321729098*t+635215229892726*n₀+128784291636470*n₁+405343174400780*n₃+9617865342960*E-57797708174080*tau,
      -8772018474842419750+65696988271838*t+634632407011946*n₀+128534892818410*n₁+405684692882980*n₃+9609851412560*E-57806086248960*tau,
      -8799037618529830310+65702996659678*t+634650390090346*n₀+128552875896810*n₁+405684692882980*n₃+9625586606160*E-57789302000640*tau] corner

def cornerScale (_q : ℕ) (_corner : Fin 3) : ℤ := 1

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (![5*q,40*q,40*q] corner) (![0,0,35*q] corner) t n₀ n₁ n₃ E E tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E E tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,
      localRows1853_895.1,
      localRows1853_895.2,
      localRows1856_896.1,
      localRows1856_896.2,
      localRows2088_896.1,
      localRows2088_896.2,
      localRows2086_895.1,
      localRows2086_895.2,
      localRows2046_895.1,
      localRows2046_895.2,
      localRows2048_896.1,
      localRows2048_896.2,
      localRows2366_895.1,
      localRows2366_895.2,
      localRows2368_896.1,
      localRows2368_896.2,
      localRows2559_895.1,
      localRows2559_895.2,
      localRows2560_896.1,
      localRows2560_896.2,
      localRows3072_895.1,
      localRows3072_895.2,
      localRows3072_896.1,
      localRows3072_896.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
