import ProximityPrize.SubmissionBinaryLower.BandTiltCore6412
import ProximityPrize.SubmissionBinaryLower.BandTiltMoments6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open B6407TotalDegree (seeds_exact feeRows)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2598000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 920 : ℤ)*(T+1)-q*localMoment m 920-
    ((rankKerD (m-k) 919:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 919)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nExc : ℕ) : ℤ :=
  let c := primaryCost q T H 2168 2
  2097152*c+(n₀:ℤ)*(primaryCost q T H 3136 0-c)+n₁*(primaryCost q T H 2592 1-c)+
    n₃*(primaryCost q T H 1848 3-c)+nReg*(primaryCost q T H 2392 2-c)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card := by
  classical
  let c := primaryCost q T H 2168 2
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 3136 0-c else 0)+
        (if f.k i=1 then primaryCost q T H 2592 1-c else 0)+
        (if f.k i=3 then primaryCost q T H 1848 3-c else 0)+
        (if i∈regular f then primaryCost q T H 2392 2-c else 0) := by
    have hi := cap i
    by_cases he : exceptional f i
    · interval_cases k : f.k i <;>
        simp [primary,regular,three,excTwo,k,c,regularDepth,excDepth] <;>
        split_ifs <;> simp_all [Finset.mem_filter,exceptional,c]
    · interval_cases k : f.k i <;>
        simp [primary,regular,three,excTwo,k,c,regularDepth,excDepth] <;>
        split_ifs <;> simp_all [Finset.mem_filter,exceptional,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(920+2*m)≤T+1) (c : q*(919+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 920 q T):ℤ)-Fintype.card (Seeds (m-k) 919 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 920 q T p
  have b := seeds_exact (m-k) 919 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 31000*q≤T)
    (height : H≤40*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 920 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 919 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(920+2*m)≤T+1 ∧ q*(919+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 920 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 919 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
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
    ((∑ i,Fintype.card (Seeds (primary f i marks) 920 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 919 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (excTwo f).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

private theorem tail_col_sum : (∑ i∈Finset.range 120,((920:ℤ)+3*i+1))=131940 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i∈Finset.range 120,((920:ℤ)+3*i+1)*(2*(i:ℤ)+6972+5*i+1))=977994420 := by
  decide +kernel

theorem tail_debt (n T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 920 6972 T H (fun _ => 120)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 920 6972 T H (fun _ => 120) (fun _ => 2))≤
      n*(263880*((T:ℤ)+1)+977994420*H) := by
  have single :
      (∑ i : Fin 120,(((testBox 920 6972 T H i.val).card:ℤ)-(auxBox 920 6972 T H 2 i.val).card))≤
        263880*((T:ℤ)+1)+977994420*H := by
    have hsum : (∑ i∈Finset.range 120,((920:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(6972+5*(i:ℤ)+1)*H)) =
        263880*((T:ℤ)+1)+977994420*H := by
      have hsplit : (∑ i∈Finset.range 120,((920:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(6972+5*(i:ℤ)+1)*H)) =
          (2*((T:ℤ)+1))*(∑ i∈Finset.range 120,((920:ℤ)+3*i+1)) +
          (H:ℤ)*(∑ i∈Finset.range 120,((920:ℤ)+3*i+1)*(2*(i:ℤ)+6972+5*i+1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [←hsum, ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i _
    unfold testBox auxBox
    rw [card_box, card_box]
    have h1 : H≤T+i.val*H := ht.trans (Nat.le_add_right ..)
    have h2 : 2≤6972+5*i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0≤((920:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 920 6972 T H (fun _ => 120)):ℤ) =
      (n:ℤ)*(∑ i : Fin 120,((testBox 920 6972 T H i.val).card:ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 920 6972 T H (fun _ => 120) (fun _ => 2)):ℤ) =
      (n:ℤ)*(∑ i : Fin 120,((auxBox 920 6972 T H 2 i.val).card:ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ←mul_sub, ←Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

namespace ProximityPrize.SubmissionBinaryLower.B6412TiltCapture

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (t n₀ n₁ E f : ℤ) : ℤ := 7659309599-544*t-688*(n₀+n₁)-448*E+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 56000000*q
  (W+1)*((T+1)*5571787-q*19421857522-h*129993240)-
    (T+1)*20365271689501090+q*89239113018741053580+h*887669646440310190-
    tau*((T+1)*129993240-q*846548636120-h*59829547640)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 56000000*q
  (W-WF+2)*((T-H+1)*5562056-q*19374032548-h*129570040)-
    (T-H+1)*20315123624643896+q*88957225365751080488+h*884168402643465050-
    tau*((T-H+1)*129570040-q*843209586280-h*59569984360)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg E f : ℤ) : ℤ :=
  let T : ℕ := 56000000*q
  let c := primaryCost q T H 2168 2
  2097152*c+n₀*(primaryCost q T H 3136 0-c)+n₁*(primaryCost q T H 2592 1-c)+
    n₃*(primaryCost q T H 1848 3-c)+nReg*(primaryCost q T H 2392 2-c)+
    nReg*871008*((T:ℤ)+920*H+1)+E*(263880*((T:ℤ)+1)+977994420*H)+0*f

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight t n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(6052+920)+920*tau≤affineWeight t n₀ n₁ E f) ∧
  (1048575*(6052+920-5)+919*tau≤affineWeight t n₀ n₁ E f-(t+5242874)) ∧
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
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f wf : ℕ) (hi : wf≤5528232) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ E wf:ℤ)=affineWeight ((wf:ℤ)-5242874) n₀ n₁ E f := by
  rw [weight_int6412 _ _ _ _ hi]
  unfold affineWeight
  omega
private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight ((WF:ℤ)-5242874) n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*6972+920*tau≤W ∧ 1048575*6967+919*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [←w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤40*q) (bound : h+5*q≤H) :
    q*6972+h*920≤auxSeed q+1 ∧
    q*6967+h*919≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 920 q (auxSeed q) 6052 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 919 q (auxSeed q-H) 6048 tau h 2=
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
    sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg E f=
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg=2097152-n₀-n₁-n₃-E := by omega
  rw [ww,tw,rr]

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (wfHi : f.WF≤5528232) (height : mixed q f.F≤40*q)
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
  let nF := (finiteOnes f marks).card
  let nE := exceptionalCount f
  let wt := W f marks
  have hexc : (excTwo f).card = nE := excTwo_card_eq f
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight t n₀ n₁ nE nF := by
    change (sourceWeight nR n₃ (excTwo f).card f.WF : ℤ) = _
    rw [hexc]
    exact weight_affine nR n₀ n₁ n₃ nE nF f.WF wfHi part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤40*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 920 q T 6052 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 919 q (T-H) 6048 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt (excTwo f).card T H hT
  have hexcZ : ((excTwo f).card : ℤ) = (nE : ℤ) := by exact_mod_cast hexc
  rw [hexcZ] at ex
  have rr : (Fintype.card (B6402RegularSystem.Tests 2392 920 344 6052 (T+920*H)):ℤ)
      =871008*((T:ℤ)+920*H+1) := by
    rw [B6402RegularSystem.card_tests 2392 920 344 6052 _ (by decide) (by decide)]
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
    show 920-1=919 by decide,show 6052-4=6048 by decide,
    show 6052+920=6972 by decide,Nat.cast_add,Nat.cast_mul]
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

private theorem localRows_1845_919 : rankKerD 1845 919=2481100605 ∧ localMoment 1845 919=3880335461310 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_1848_920 : rankKerD 1848 920=2492161816 ∧ localMoment 1848 920=3903485752258 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2166_919 : rankKerD 2166 919=3529580979 ∧ localMoment 2166 919=6259820760900 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2168_920 : rankKerD 2168 920=3539838136 ∧ localMoment 2168 920=6284017828098 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2390_919 : rankKerD 2390 919=4373483395 ∧ localMoment 2390 919=8399290652900 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2392_920 : rankKerD 2392 920=4385380008 ∧ localMoment 2392 920=8429573891042 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2591_919 : rankKerD 2591 919=5209283404 ∧ localMoment 2591 919=10693339239950 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_2592_920 : rankKerD 2592 920=5218386508 ∧ localMoment 2592 920=10717431398442 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_3136_919 : rankKerD 3136 919=7849348424 ∧ localMoment 3136 919=18936499619170 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows_3136_920 : rankKerD 3136 920=7856723676 ∧ localMoment 3136 920=18957192513610 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![-361624282208171554+15021438419100*t+228997208135188*n₀+35510979857788*n₁+191130594619932*n₃+7489546728264*E-23696509223560*tau,
      -342286968067716194+14915342200900*t+228676056189878*n₀+35374632463878*n₁+191319154330432*n₃+7449040165104*E-23701044174960*tau,
      -356969303224708494+14918864977500*t+228686246845878*n₀+35384823119878*n₁+191319154330432*n₃+7455675941104*E-23691959460160*tau] corner
  else
    ![-723248558962599618+30042876569808*t+457994412180566*n₀+71021959081470*n₁+382261185827044*n₃+14979093322848*E-47393018023920*tau,
      -684573930681688898+29830684133408*t+457352108289946*n₀+70749264293650*n₁+382638305248044*n₃+14898080196528*E-47402087926720*tau,
      -713938600995673498+29837729686608*t+457372489601946*n₀+70769645605650*n₁+382638305248044*n₃+14911351748528*E-47383918497120*tau] corner

def cornerScale (_q : ℕ) (_corner : Fin 3) : ℤ := 1

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,40*q,40*q] corner) (![0,0,35*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,
      localRows_1845_919.1,
      localRows_1845_919.2,
      localRows_1848_920.1,
      localRows_1848_920.2,
      localRows_2166_919.1,
      localRows_2166_919.2,
      localRows_2168_920.1,
      localRows_2168_920.2,
      localRows_2390_919.1,
      localRows_2390_919.2,
      localRows_2392_920.1,
      localRows_2392_920.2,
      localRows_2591_919.1,
      localRows_2591_919.2,
      localRows_2592_920.1,
      localRows_2592_920.2,
      localRows_3136_919.1,
      localRows_3136_919.2,
      localRows_3136_920.1,
      localRows_3136_920.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6412TiltCapture
