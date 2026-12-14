import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.R6966ProofPadeCutoff
set_option Elab.async false

-- merged module R6966ProofHelperWindowNative
section Merged_R6966ProofHelperWindowNative

set_option Elab.async false

namespace Research6966.HelperWindowNative
open Polynomial Finset
open HelperWindowCertificate
open HelperWindowIntervals (box axis)
open HelperAvoidance (debitAt rectSlots)
open K1_14 (Equation L Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (SeedField Surface Parent)
open PadeNativeQuotient (Native)
open scoped Polynomial
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false


private theorem top_pos {b : Witness} (checked : Verified b) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) : 0 < b.top h := by
  by_cases nz : b.B = 0
  · have res := checked.caps.2.2.2.2
    have zero : b.reserve = 0 := by omega
    change 0 < b.m*agreement-2*h*b.reserve
    rw [zero, Nat.mul_zero, Nat.sub_zero]
    exact Nat.mul_pos checked.caps.2.2.2.1 (by decide)
  · have narrow : 0 < 131071-h := by have last : lastHeight = 2499 := rfl; omega
    exact (Nat.mul_pos (Nat.pos_of_ne_zero nz) narrow).trans_le
      (weight_room b lo hi checked.caps.2.2.2.2 checked.width_at_first)

def orient (narrow : Fin 2) (f : Fin 2 → ℕ) (z : Fin 2) : ℕ :=
  if z = narrow then f 1 else f 0

private theorem area_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    KoalaRect.area (orient narrow U) = KoalaRect.area U := by
  fin_cases narrow
  · change (U 1+1)*(U 0+1) = (U 0+1)*(U 1+1)
    exact Nat.mul_comm _ _
  · rfl

private theorem sum_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    orient narrow U 0+orient narrow U 1 = U 0+U 1 := by
  fin_cases narrow
  · change U 1+U 0=U 0+U 1
    exact Nat.add_comm _ _
  · rfl

private theorem slots_orient (narrow : Fin 2) (U d : Fin 2 → ℕ) :
    rectSlots (orient narrow U) (orient narrow d) = rectSlots U d := by
  funext k
  have fit : (∀ z,k*orient narrow d z ≤ orient narrow U z) ↔ (∀ z,k*d z ≤ U z) := by
    fin_cases narrow
    · constructor <;> intro h z <;> fin_cases z
      · exact h 1
      · exact h 0
      · exact h 1
      · exact h 0
    · constructor <;> intro h z <;> fin_cases z
      · exact h 0
      · exact h 1
      · exact h 0
      · exact h 1
  unfold rectSlots
  by_cases room : ∀ z,k*d z ≤ U z
  · rw [ite_eq_left (fit.mpr room),ite_eq_left room]
    have eq : (fun z => orient narrow U z-k*orient narrow d z) =
        orient narrow (fun z => U z-k*d z) := by
      funext z
      by_cases same : z=narrow <;> simp only [orient,same,ite_true,ite_false]
    rw [eq,area_orient]
  · rw [ite_eq_right (fun h => room (fit.mp h)),ite_eq_right room]

private theorem rectangle_orient {b : Witness} (checked : Verified b) (rect : b.rect = true) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (narrow : Fin 2) :
    KoalaRect.rectDebit h b.nodes b.pole (orient narrow (box seedCap b.v))+
        (∑ W ∈ range (b.top h), debitAt b.shape h (b.top h) W b.degree 1 b.weight
          (rectSlots (orient narrow (box seedCap b.v)) (orient narrow (axis b.lower)))) <
      KoalaRect.area (orient narrow (box seedCap b.v))*
        K1_14.shapeSum b.shape (fun q j => b.top h+j-q*(131071-h)) := by
  rw [KoalaRect.rectDebit,area_orient,slots_orient,sum_orient]
  exact checked.rectangle rect lo hi

/-- A catalogue bank bounds the projected product on the actual native
graph. The buffered avoiding row exists in the stated CRT source and
retains the required order at every terminal parent. -/
theorem projected_bounds {b : Witness} (checked : Verified b) {h : ℕ} {D : PoleData h}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (Crt : CRTLift D) (word : K1.I → L)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (phys : HelperPhysicalModel.Model Crt N.poly)
    (degree : G.graphDegree = b.degree) (seeded : K1_14_2.UsesSeed N.poly)
    {parents : Finset Surface} {H : Equation} (chosen : NativeWitnessBank.witnessed N parents H)
    {E : Shape} (fits : TerminalBanks.inside b.shape E) (width : Fin 2 → ℕ) (narrow : Fin 2)
    (axisHigh : ∀ j i z, ((N.poly.coeff j).coeff i).degreeOf z ≤ width z)
    (axisLow : if b.rect then b.lower ≤ PadeNativeQuotient.axis N.poly narrow else b.lower ≤ seedDegree N.poly)
    (geo : ∀ q ∈ parents, Parent q) (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word agreement E q) :
    (b.reserve+1)*H.natDegree ≤ b.shape.B+(G.graphDegree-1)*b.shape.J ∧
      ∀ z, (b.reserve+1)*KoalaRect.axisDegree H z ≤
        (if b.rect then orient narrow (box seedCap b.v) z else b.v)+b.shape.J*width z := by
  have hp : 0 < h := (show 0 < firstHeight by decide).trans_le lo
  have hl : h ≤ 131070 := hi.trans (by decide)
  have wide : b.shape.B*(131071-h) ≤ b.top h := weight_room b lo hi checked.caps.2.2.2.2 checked.width_at_first
  have nt := top_pos checked lo hi
  have cut := cutoff_order b nt
  have char : b.shape.U < K1.p := by
    apply lt_of_le_of_lt _ (show seedCap < K1.p by decide)
    change (if b.rect then seedCap else b.v) ≤ seedCap
    split
    · exact le_rfl
    · exact checked.caps.2.2.1
  have charB : b.shape.B < K1.p := checked.caps.1.trans_lt (by decide)
  have reserve : b.reserve+1 < K1.p := by
    have cap := checked.caps.2.2.2.2.trans checked.caps.1
    exact (show b.reserve+1 ≤ 5586 by omega).trans_lt (by decide)
  have available := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, degree, NativeGraphMarks.slope_degree N gp] at available
  have spent := Nat.mul_le_mul_right b.degree (Nat.sub_le_sub_left hi 131071)
  rw [Nat.mul_comm (131071-lastHeight) b.degree] at spent
  have lCap : b.weight ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by
    change b.degree*(131071-lastHeight)-1 ≤ _
    omega
  cases tag : b.rect
  · have positive := checked.triangle tag lo hi
    rw [← degree] at positive
    have low : b.lower ≤ seedDegree N.poly := by simpa only [tag,Bool.false_eq_true,ite_false] using axisLow
    have seedU : b.bank.shape.U = b.v := by
      simp only [Witness.bank,Witness.shape,tag,Bool.false_eq_true,ite_false]
    have shapeEq : b.bank.shape = b.shape := rfl
    have result := NativeWitnessBank.triangular hp hl Crt word N gp phys chosen b.bank width seeded char charB
      lCap low axisHigh wide nt checked.node_eq checked.pole_ge (by rw [seedU, shapeEq]; exact positive)
      cut fits reserve geo pass
    simpa only [tag,Bool.false_eq_true,ite_false,Witness.bank,Witness.shape] using result
  · have positive := rectangle_orient checked tag lo hi narrow
    rw [← degree] at positive
    have low (z : Fin 2) : orient narrow (axis b.lower) z ≤ PadeNativeQuotient.axis N.poly z := by
      by_cases same : z = narrow
      · subst z
        rw [orient,ite_eq_left rfl]
        change b.lower ≤ PadeNativeQuotient.axis N.poly narrow
        simpa only [tag,ite_true] using axisLow
      · rw [orient,ite_eq_right same]
        change 0 ≤ PadeNativeQuotient.axis N.poly z
        exact Nat.zero_le _
    have boxSum : orient narrow (box seedCap b.v) 0+orient narrow (box seedCap b.v) 1 ≤ b.shape.U := by
      rw [sum_orient]
      change seedCap-b.v+b.v ≤ (if b.rect then seedCap else b.v)
      rw [tag, ite_eq_left rfl, Nat.sub_add_cancel checked.caps.2.2.1]
    have result := NativeWitnessBank.rectangle hp hl Crt word N gp phys chosen (orient narrow (box seedCap b.v))
      (orient narrow (axis b.lower)) width seeded char charB lCap low axisHigh boxSum wide nt checked.node_eq.le checked.pole_ge
      positive cut fits reserve geo pass
    simpa only [tag,ite_true] using result

end Research6966.HelperWindowNative

end Merged_R6966ProofHelperWindowNative

-- merged module R6966ProofSpreadGain
section Merged_R6966ProofSpreadGain

set_option Elab.async false

-- merged module R6966ProofSpreadStrip
section Merged_R6966ProofSpreadStrip

namespace Research6966.SpreadStrip
open Finset PadeRank

private theorem widths (b j : ℕ) :
    (positions b j).card = ∑ i ∈ range j, (b-i) := by
  classical
  unfold positions
  rw [card_filter,sum_product]
  apply sum_congr rfl
  intro i _
  change (∑ x ∈ range b, if i+x<b then 1 else 0)=b-i
  rw [← card_filter]
  have eq : (range b).filter (fun x => i+x<b)=range (b-i) := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [eq,card_range]

/-- Exact new symbols on restriction to a primitive slope graph. Both
shape bounds are exclusive; the last slope grades can have fewer columns. -/
theorem slice (b j a : ℕ) :
    (positions (b+1) (j+1)).card - (positions ((b+1)-(a+1)) j).card =
      (b+1) + ∑ i ∈ range (min b j), min a (b-i) := by
  rw [widths,widths,sum_range_succ']
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  have e : (∑ i ∈ range j, (b-i)) =
      (∑ i ∈ range j, (b-a-i)) + ∑ i ∈ range j, min a (b-i) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    omega
  have f : (∑ i ∈ range j, min a (b-i))=∑ i ∈ range (min b j), min a (b-i) := by
    symm; apply sum_subset (range_mono (Nat.min_le_right ..))
    intro i hi cut
    simp only [mem_range,lt_min_iff] at *
    omega
  omega

private theorem deficits (b j a : ℕ) :
    (∑ i ∈ range (min b j), (a-(b-i))) ≤ ∑ i ∈ range a, i := by
  classical
  let s := (range (min b j)).filter (fun i => 0<a-(b-i))
  let f := fun i : ℕ => a-(b-i)
  have eq : (∑ i ∈ s, f i)=∑ i ∈ range (min b j), f i := by
    apply sum_subset (filter_subset ..)
    intro i hi outside
    simp only [mem_filter,hi,true_and,not_lt] at outside
    change a-(b-i)=0
    omega
  rw [←eq]
  have inj : Set.InjOn f ↑s := by
    intro i hi k hk same
    simp only [s,Finset.mem_coe,mem_filter,mem_range,lt_min_iff] at hi hk
    dsimp [f] at same
    omega
  have sub : s.image f⊆range a := by
    intro i hi
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
    simp only [s,mem_filter,mem_range,lt_min_iff] at hk
    simp only [mem_range,f]
    omega
  have im : (∑ i ∈ s.image f, i)=∑ i ∈ s, f i := sum_image (f:=id) inj
  rw [← im]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

theorem slice_with_tail (b j a : ℕ) :
    b+1 + a*min b j ≤ (positions (b+1) (j+1)).card -
      (positions ((b+1)-(a+1)) j).card + ∑ i ∈ range a, i := by
  rw [slice]
  have e : (∑ i ∈ range (min b j), min a (b-i)) +
      (∑ i ∈ range (min b j), (a-(b-i)))=a*min b j := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range (min b j), a := sum_congr rfl fun i _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  have d:=deficits b j a
  omega

theorem slice_full {b j a:ℕ} (room:j+a≤b+1) :
    (positions (b+1) (j+1)).card - (positions ((b+1)-(a+1)) j).card =
      b+1+a*min b j := by
  rw [slice]
  congr 1
  calc
    _=∑ _ ∈ range (min b j), a := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_range,lt_min_iff] at hi
      omega
    _=_ := by simp [Nat.mul_comm]

end Research6966.SpreadStrip

end Merged_R6966ProofSpreadStrip

-- merged module R6966ProofSpreadLines
section Merged_R6966ProofSpreadLines

namespace Research6966.SpreadLines
open Finset

def affine (b s n : ℕ) := n*b-s*(n*(n-1)/2)

private theorem affine_sum (b s n:ℕ) (last:s*(n-1)≤b) :
    (∑ i∈range n,(b-s*i))=affine b s n := by
  have e : (∑ i∈range n,(b-s*i)) + ∑ i∈range n,s*i = n*b := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _∈range n,b := by
        apply sum_congr rfl
        intro i hi
        exact Nat.sub_add_cancel ((Nat.mul_le_mul_left s (by have := mem_range.mp hi; omega)).trans last)
      _ = _ := by simp
  rw [←mul_sum,Finset.sum_range_id] at e
  unfold affine
  omega

private theorem between {b s c t i last:ℕ} (first:b≤c)
    (endPt:b+t*last≤c+s*last) (hi:i≤last) : b+t*i≤c+s*i := by
  by_cases h:t≤s
  · exact Nat.add_le_add first (Nat.mul_le_mul_right i h)
  · have eq : t=s+(t-s) := by omega
    have e (k:ℕ) : t*k=s*k+(t-s)*k := calc
      t*k = (s+(t-s))*k := congrArg (·*k) eq
      _=_ := Nat.add_mul ..
    rw [e last] at endPt
    rw [e i]
    have := Nat.mul_le_mul_left (t-s) hi
    omega

def segment (b s c t n : ℕ) : ℕ :=
  if s*(n-1)≤b ∧ t*(n-1)≤c ∧ b≤c ∧ b+t*(n-1)≤c+s*(n-1)
  then affine b s n else 0

private theorem segment_le (b s c t n:ℕ) :
    segment b s c t n≤∑ i∈range n,min (b-s*i) (c-t*i) := by
  unfold segment
  split
  · rename_i ok
    rw [←affine_sum b s n ok.1]
    apply sum_le_sum
    intro i hi
    have hh:i≤n-1:=by have := mem_range.mp hi;omega
    have ordered:=between ok.2.2.1 ok.2.2.2 hh
    have low: s*i≤b:=(Nat.mul_le_mul_left _ hh).trans ok.1
    have high:t*i≤c:=(Nat.mul_le_mul_left _ hh).trans ok.2.1
    omega
  · exact Nat.zero_le _

/-- An unchecked proposed crossing is safe because both selected lines
are tested at both ends of their own segment. -/
def splitLower (b s c t n pivot:ℕ) : ℕ :=
  let k:=min n pivot
  segment c t b s k + segment (b-s*k) s (c-t*k) t (n-k)

theorem split_le (b s c t n pivot:ℕ) :
    splitLower b s c t n pivot ≤ ∑ i∈range n,min (b-s*i) (c-t*i) := by
  let k:=min n pivot
  have add : k+(n-k)=n := by dsimp [k];omega
  calc
    _ ≤ (∑ i∈range k,min (c-t*i) (b-s*i)) +
          ∑ i∈range (n-k),min ((b-s*k)-s*i) ((c-t*k)-t*i) :=
      Nat.add_le_add (segment_le ..) (segment_le ..)
    _ = ∑ i∈range (k+(n-k)),min (b-s*i) (c-t*i) := by
      rw [sum_range_add]
      congr 1
      · exact sum_congr rfl fun _ _ => min_comm ..
      · exact sum_congr rfl fun _ _ => by simp only [Nat.mul_add,Nat.sub_sub]
    _ = _ := by rw [add]

def minSum (b s c t n:ℕ) : ℕ :=
  if s=t then segment (min b c) s (max b c) t n
  else if t<s then splitLower b s c t n ((b-c+(s-t)-1)/(s-t))
  else splitLower c t b s n ((c-b+(t-s)-1)/(t-s))

theorem minSum_le (b s c t n:ℕ) :
    minSum b s c t n ≤ ∑ i∈range n,min (b-s*i) (c-t*i) := by
  unfold minSum
  split
  · rename_i eq
    subst t
    rcases le_total b c with h|h
    · simpa [min_eq_left h,max_eq_right h] using segment_le b s c s n
    · simp only [min_eq_right h,max_eq_left h]
      simpa only [min_comm] using segment_le c s b s n
  · split
    · exact split_le ..
    · simpa only [min_comm] using split_le c t b s n ((c-b+(t-s)-1)/(t-s))

end Research6966.SpreadLines

end Merged_R6966ProofSpreadLines

-- merged module R6966ProofSpreadGain
section Merged_R6966ProofSpreadGain

namespace Research6966.SpreadGain
open Finset PadeRank
set_option maxHeartbeats 1100000

def count (a B J k : ℕ) : ℕ := min k (min (J+1) (B/a+1))

def full (a B J m : ℕ) : ℕ := min m ((B-J)/(a-1))

def pivot (a B J m : ℕ) : ℕ := if J ≤ B then min m ((B-J)/(a-1)+1) else 0

def loss (a : ℕ) : ℕ := (a-1)*(a-2)/2

def lower (B J a n k : ℕ) : ℕ :=
  let m := count a B J k
  if a = 1 then SpreadLines.minSum (B+1) 1 (n*k) n m else
    let f := full a B J m
    let p := pivot a B J m
    let first := SpreadLines.minSum (B+(a-1)*J+1) (2*a-1) (n*k) n p
    let tail := SpreadLines.minSum (a*(B-a*p)+1) (a*a) (n*(k-p)) n (m-p)
    first+(tail-(m-p)*loss a)-(p-f)*loss a

private def slot (a n k b j i : ℕ) : ℕ :=
  let B := b-a*i
  let J := j-i
  if B = 0 ∨ J = 0 then 0 else
    (positions B J).card-(positions (B-a) (J-1)).card-imageAllowance B J a n (k-i)

private theorem gain_sum (a n k b j : ℕ) :
    gain a n k b j = ∑ i ∈ range k, slot a n k b j i := by
  induction k generalizing b j with
  | zero => simp [gain]
  | succ k ih =>
    rw [gain]
    by_cases zero : b=0 ∨ j=0
    · rw [ite_eq_left zero]
      symm
      apply sum_eq_zero
      intro i _
      rcases zero with zb | zj
      · simp [slot,zb]
      · simp [slot,zj]
    · rw [ite_eq_right zero, ih, sum_range_succ']
      have next (i : ℕ) : slot a n (k+1) b j (i+1) = slot a n k (b-a) (j-1) i := by
        have hb : b-a*(i+1)=(b-a)-a*i := by rw [Nat.mul_add,Nat.mul_one,Nat.sub_sub,Nat.add_comm (a*i)]
        have hj : j-(i+1)=(j-1)-i := by omega
        have hk : k+1-(i+1)=k-i := by omega
        simp only [slot,hb,hj,hk]
      rw [show (∑ i ∈ range k, slot a n (k+1) b j (i+1)) = ∑ i ∈ range k, slot a n k (b-a) (j-1) i from
        sum_congr rfl (fun i _ => next i)]
      simp only [slot,Nat.mul_zero,Nat.sub_zero,ite_eq_right zero]
      exact Nat.add_comm _ _

private def width (a b j : ℕ) : ℕ := b+1+(a-1)*min b j

private def strip (a b j : ℕ) : ℕ :=
  (positions (b+1) (j+1)).card - (positions (b+1-a) j).card

private theorem full_strip (a b j : ℕ) (ap : 0 < a)
    (room : a=1 ∨ j+(a-1)≤b+1) : strip a b j = width a b j := by
  have aa : a-1+1=a := Nat.sub_add_cancel ap
  rcases room with one | fits
  · subst a
    simpa [strip,width] using SpreadStrip.slice b j 0
  · simpa only [strip,width,aa] using (SpreadStrip.slice_full (b:=b) (j:=j) (a:=a-1) fits)

private theorem all_strips (a b j : ℕ) (ap : 0 < a) : width a b j ≤ strip a b j+loss a := by
  have aa : a-1+1=a := Nat.sub_add_cancel ap
  have estimate := SpreadStrip.slice_with_tail b j (a-1)
  rw [sum_range_id, Nat.sub_sub, show 1+1=2 by decide, aa] at estimate
  exact estimate

private theorem width_mono (a j : ℕ) {lo hi : ℕ} (le : lo ≤ hi) :
    width a lo j ≤ width a hi j :=
  Nat.add_le_add (Nat.succ_le_succ le) (Nat.mul_le_mul_left _ (min_le_min le le_rfl))

private theorem slot_at (a n k B J i : ℕ) (ib : a*i ≤ B) (ij : i ≤ J) :
    slot a n k (B+1) (J+1) i =
      strip a (B-a*i) (J-i) - (width a (B-a*i) (J-i)-n*(k-i)) := by
  have b : B+1-a*i=(B-a*i)+1 := by omega
  have j : J+1-i=(J-i)+1 := by omega
  unfold slot
  dsimp only
  rw [b,j]
  simp only [Nat.add_one_ne_zero,false_or,ite_false,imageAllowance,strip,width,Nat.add_sub_cancel]

private theorem slot_lower (a n k BL B J i L c : ℕ) (le : BL ≤ B) (valid : a*i ≤ BL) (ij : i ≤ J)
    (cap : c ≤ width a (BL-a*i) (J-i))
    (budget : width a (B-a*i) (J-i) ≤ strip a (B-a*i) (J-i)+L) :
    min c (n*(k-i)) ≤ slot a n k (B+1) (J+1) i+L := by
  have actual := cap.trans (width_mono a (J-i) (Nat.sub_le_sub_right le _))
  rw [slot_at a n k B J i (valid.trans le) ij]
  omega

private theorem counting {a B J k i : ℕ} (ap : 0 < a) (inRange : i < count a B J k) :
    i ≤ J ∧ i < k ∧ a*i ≤ B := by
  unfold count at inRange
  rw [lt_min_iff,lt_min_iff] at inRange
  obtain ⟨ik,ij,ib⟩ := inRange
  have b := (Nat.le_div_iff_mul_le ap).mp (Nat.lt_succ_iff.mp ib)
  exact ⟨Nat.lt_succ_iff.mp ij,ik,by simpa only [Nat.mul_comm i a] using b⟩

private theorem first_width {a B J m i : ℕ} (ap : 1 < a) (im : i < pivot a B J m)
    (ib : a*i≤B) (ij : i≤J) :
    width a (B-a*i) (J-i) = B+(a-1)*J+1-(2*a-1)*i := by
  have a₁ : 0<a-1 := by omega
  have ok : J≤B := by by_contra no; simp only [pivot,ite_eq_right no,Nat.not_lt_zero] at im
  have t : i≤(B-J)/(a-1) := by
    rw [pivot,ite_eq_left ok,lt_min_iff] at im
    omega
  have jfits := (Nat.le_div_iff_mul_le a₁).mp t
  have split : (a-1)*i+i=a*i := by rw [← Nat.succ_mul]; congr 1; omega
  rw [Nat.mul_comm i (a-1)] at jfits
  have jle : J-i≤B-a*i := by omega
  unfold width
  rw [min_eq_right jle]
  have cap : (a-1)*(J-i)+(a-1)*i=(a-1)*J := by rw [← Nat.mul_add,Nat.sub_add_cancel ij]
  have line : a*i+(a-1)*i=(2*a-1)*i := by rw [← Nat.add_mul]; congr 1; omega
  omega

private theorem first_room {a B J m i : ℕ} (ap : 1 < a) (im : i < full a B J m)
    (ib : a*i≤B) (ij : i≤J) : J-i+(a-1)≤B-a*i+1 := by
  have a₁ : 0<a-1 := by omega
  have ok : J≤B := by
    by_contra no
    simp only [full,Nat.sub_eq_zero_of_le (show B≤J by omega),Nat.zero_div,_root_.min_zero,Nat.not_lt_zero] at im
  have t : i+1≤(B-J)/(a-1) := by
    rw [full,lt_min_iff] at im
    omega
  have jfits := (Nat.le_div_iff_mul_le a₁).mp t
  rw [Nat.mul_comm (i+1),Nat.mul_add,Nat.mul_one] at jfits
  have split : (a-1)*i+i=a*i := by rw [← Nat.succ_mul]; congr 1; omega
  omega

private theorem tail_width {a B J m i : ℕ} (ap : 1 < a) (im : i < m)
    (ip : pivot a B J m ≤ i) :
    width a (B-a*i) (J-i) = a*(B-a*i)+1 := by
  have a₁ : 0<a-1 := by omega
  have split : (a-1)*i+i=a*i := by rw [← Nat.succ_mul]; congr 1; omega
  have ble : B-a*i ≤ J-i := by
    by_cases room : J≤B
    · rw [pivot,ite_eq_left room] at ip
      have below : (B-J)/(a-1) < i := by omega
      have cap := (Nat.div_lt_iff_lt_mul a₁).mp below
      rw [Nat.mul_comm i (a-1)] at cap
      omega
    · omega
  unfold width
  rw [min_eq_left ble]
  have eq := congrArg (fun x => x*(B-a*i)) (Nat.sub_add_cancel (show 1≤a by omega) : a-1+1=a)
  rw [Nat.add_mul,Nat.one_mul] at eq
  omega

/-- The cost of suppressing the graph in its retained descendants. The
estimate may use a smaller degree box than the one in the actual bank. -/
theorem lower_le (BL B J a n k : ℕ) (ap : 0 < a) (boxLe : BL ≤ B) :
    lower BL J a n k ≤ gain a n k (B+1) (J+1) := by
  classical
  let m := count a BL J k
  have mk : m≤k := min_le_left _ _
  let g (i : ℕ) := slot a n k (B+1) (J+1) i
  have take : (∑ i ∈ range m, g i) ≤ gain a n k (B+1) (J+1) := by
    rw [gain_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono mk) (by intros; exact Nat.zero_le _)
  unfold lower
  dsimp only
  have boxAt (i : ℕ) (mem : i < m) := counting ap mem
  by_cases one : a=1
  · rw [ite_eq_left one]
    refine (SpreadLines.minSum_le ..).trans ((sum_le_sum (fun i mem => ?_)).trans take)
    obtain ⟨jle,ik,bfit⟩ := boxAt i (mem_range.mp mem)
    have cap : BL+1-1*i ≤ width a (BL-a*i) (J-i) := by
      rw [one]
      simp only [width,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.one_mul]
      omega
    have full := full_strip a (B-a*i) (J-i) ap (Or.inl one)
    have rel := slot_lower a n k BL B J i 0 _ boxLe bfit jle cap (by rw [full,Nat.add_zero])
    rwa [Nat.mul_sub_left_distrib,Nat.add_zero] at rel
  · rw [ite_eq_right one]
    have ag : 1<a := by omega
    let f := full a BL J m
    let p := pivot a BL J m
    let δ := loss a
    have pm : p≤m := by unfold p pivot; split <;> omega
    have fp : f≤p := by
      by_cases room : J≤BL
      · simpa only [p,pivot,ite_eq_left room,f,full] using
          (min_le_min (le_rfl : m≤m) (Nat.le_succ ((BL-J)/(a-1))))
      · have no : BL-J=0 := by omega
        simp only [p,pivot,ite_eq_right room,f,full,no,Nat.zero_div,_root_.min_zero]
        exact le_rfl
    have first :
        SpreadLines.minSum (BL+(a-1)*J+1) (2*a-1) (n*k) n p ≤ (∑ i ∈ range p,g i)+(p-f)*δ := by
      have penalty : (∑ i ∈ range p, if i<f then 0 else δ)=(p-f)*δ := by
        rw [← sum_range_add_sum_Ico (fun i => if i<f then 0 else δ) fp]
        rw [sum_eq_zero (fun i hi => ite_eq_left (mem_range.mp hi)),Nat.zero_add]
        calc
          _ = ∑ _i ∈ Ico f p,δ := sum_congr rfl (fun i hi => ite_eq_right (Nat.not_lt.mpr (mem_Ico.mp hi).1))
          _ = _ := by simp [Nat.card_Ico]
      refine (SpreadLines.minSum_le ..).trans ?_
      rw [← penalty,← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      obtain ⟨jle,ik,bfit⟩ := boxAt i ((mem_range.mp hi).trans_le pm)
      have cap := (first_width ag (mem_range.mp hi) bfit jle).ge
      rw [← Nat.mul_sub_left_distrib]
      by_cases inside : i<f
      · rw [ite_eq_left inside]
        have room := first_room ag inside bfit jle
        have widened : J-i+(a-1)≤B-a*i+1 := room.trans (Nat.succ_le_succ (Nat.sub_le_sub_right boxLe _))
        exact slot_lower a n k BL B J i _ _ boxLe bfit jle cap (by rw [full_strip a _ _ ap (Or.inr widened),Nat.add_zero])
      · rw [ite_eq_right inside]
        exact slot_lower a n k BL B J i _ _ boxLe bfit jle cap (all_strips a _ _ ap)
    have tail :
        SpreadLines.minSum (a*(BL-a*p)+1) (a*a) (n*(k-p)) n (m-p) ≤
          (∑ i ∈ range (m-p),g (p+i))+(m-p)*δ := by
      refine (SpreadLines.minSum_le ..).trans ?_
      rw [← show (∑ _ ∈ range (m-p),δ)=(m-p)*δ by simp,← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have ind : p+i < m := by have := mem_range.mp hi; omega
      obtain ⟨jle,ik,bfit⟩ := boxAt (p+i) ind
      have cap : a*(BL-a*p)+1-a*a*i ≤ width a (BL-a*(p+i)) (J-(p+i)) := by
        rw [tail_width ag ind (Nat.le_add_right p i)]
        have eq : a*(BL-a*(p+i))=a*(BL-a*p)-a*a*i := by
          rw [Nat.mul_add,← Nat.sub_sub,Nat.mul_sub_left_distrib,Nat.mul_assoc]
        have bounded : a*a*i≤a*(BL-a*p) := by
          rw [Nat.mul_assoc]
          apply Nat.mul_le_mul_left
          rw [Nat.mul_add] at bfit
          omega
        omega
      rw [← Nat.mul_sub_left_distrib,Nat.sub_sub]
      exact slot_lower a n k BL B J (p+i) _ _ boxLe bfit jle cap (all_strips a _ _ ap)
    have combine := sum_range_add g p (m-p)
    rw [Nat.add_sub_of_le pm] at combine
    have bank := take
    change SpreadLines.minSum (BL+(a-1)*J+1) (2*a-1) (n*k) n p+
      (SpreadLines.minSum (a*(BL-a*p)+1) (a*a) (n*(k-p)) n (m-p)-(m-p)*δ)-(p-f)*δ ≤ _
    omega

end Research6966.SpreadGain

end Merged_R6966ProofSpreadGain

end Merged_R6966ProofSpreadGain

-- merged module R6966ProofSpreadWindow
section Merged_R6966ProofSpreadWindow

set_option Elab.async false

namespace Research6966.SpreadWindow
open Finset
open K1_14 (Shape shapeSum)
open K1_14_4 (gradeWidth gradeWidth_card shapeSum_swap)
open PadeFiltered (physicalWindow)
open KoalaRect (area rectCapacity rectPower rectGrade)
set_option maxHeartbeats 1000000

def size (B J : ℕ) : ℕ :=
  let j := min B J
  (j+1)*(B+1)-j*(j+1)/2

def boundary (B J step W : ℕ) : ℕ :=
  let q := min B (W/step)
  size q J + if q < B then min J (q+1)+1-((q+1)*step-W) else 0

def lex (B J e k : ℕ) : ℕ :=
  size B J-SpreadLines.minSum (B+1) 1 (k*e) e (min k (min (J+1) (B+1)))

theorem size_eq (B J : ℕ) : size B J = ∑ j ∈ range (J+1), (B+1-j) := by
  let t := min B J
  have tj : t≤J := min_le_right _ _
  have cut : (∑ j ∈ range (t+1), (B+1-j)) = ∑ j ∈ range (J+1), (B+1-j) := by
    apply sum_subset (range_mono (Nat.succ_le_succ tj))
    intro j mem out
    simp only [mem_range] at mem out
    dsimp only [t] at out
    omega
  rw [← cut]
  have eq : (∑ j ∈ range (t+1), (B+1-j)) + ∑ j ∈ range (t+1), j = (t+1)*(B+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ range (t+1), (B+1) := by
        apply sum_congr rfl
        intro j hj
        have bound := (mem_range.mp hj).le.trans (Nat.succ_le_succ (min_le_left B J))
        exact Nat.sub_add_cancel bound
      _ = _ := by simp
  rw [sum_range_id,Nat.add_sub_cancel,Nat.mul_comm (t+1) t] at eq
  unfold size
  change (t+1)*(B+1)-t*(t+1)/2 = _
  omega

private theorem shape_size (B J : ℕ) :
    (∑ q ∈ range (B+1), (min q J+1)) = size B J := by
  let s : Shape := ⟨0,B,J,0⟩
  have e := shapeSum_swap s (fun _ _ => 1)
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.mul_one, card_range, shapeSum, s] at e
  exact e.symm.trans (size_eq B J).symm

theorem weight_iff (step j i W : ℕ) (pos : 0 < step) :
    step*i+(step-1)*j≤W ↔ (j+i)*step≤W+j := by
  have v := congrArg (fun t => t*j) (Nat.sub_add_cancel pos : step-1+1=step)
  rw [Nat.add_mul,Nat.one_mul] at v
  rw [Nat.add_mul, Nat.mul_comm j step, Nat.mul_comm i step]
  omega

private theorem card_slope (B J step W : ℕ) (wp : 0 < step) :
    (physicalWindow B J step W).card = ∑ j ∈ range (J+1), gradeWidth step B W j := by
  classical
  rw [physicalWindow,PadeRank.positions,filter_filter,card_filter,sum_product]
  apply sum_congr rfl
  intro j _
  rw [← card_filter]
  have row : ((range (B+1)).filter (fun i =>
      j+i<B+1 ∧ step*i+(step-1)*j≤W)) = range (gradeWidth step B W j) := by
    ext i
    simp only [mem_filter,mem_range,weight_iff step j i W wp,gradeWidth,
      ← Nat.le_div_iff_mul_le wp]
    omega
  rw [row,card_range]

private theorem card_grade (B J step W : ℕ) (wp : 0 < step) :
    (physicalWindow B J step W).card =
      ∑ q ∈ range (B+1), ∑ j ∈ range (min q J+1), if q*step≤W+j then 1 else 0 := by
  let s : Shape := ⟨0,B,J,0⟩
  rw [card_slope B J step W wp]
  simp_rw [gradeWidth_card step B W _ wp]
  exact shapeSum_swap s (fun q j => if q*step≤W+j then 1 else 0)

theorem boundary_eq (B J step W : ℕ) (small : J < step) :
    boundary B J step W = (physicalWindow B J step W).card := by
  classical
  have wp : 0 < step := by omega
  rw [card_grade B J step W wp]
  let q := min B (W/step)
  let slots (i : ℕ) := ∑ j ∈ range (min i J+1), if i*step≤W+j then 1 else 0
  change size q J+(if q < B then min J (q+1)+1-((q+1)*step-W) else 0) =
    ∑ i ∈ range (B+1), slots i
  have qb : q≤B := min_le_left _ _
  have full : q*step≤W := (Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
  have complete : (∑ i ∈ range (q+1), slots i) = size q J := by
    rw [← shape_size]
    apply sum_congr rfl
    intro i hi
    unfold slots
    have ready := (Nat.mul_le_mul_right step (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans full
    have ready' (j : ℕ) : i*step≤W+j := ready.trans (Nat.le_add_right _ _)
    simp [ready']
  rw [← sum_range_add_sum_Ico slots (Nat.succ_le_succ qb),complete]
  congr 1
  by_cases next : q < B
  · rw [ite_eq_left next, sum_eq_single (q+1)]
    · have test (j : ℕ) : (q+1)*step≤W+j ↔ (q+1)*step-W≤j := by omega
      unfold slots
      simp only [test]
      rw [← card_filter]
      have eq : ((range (min (q+1) J+1)).filter (fun j => (q+1)*step-W≤j)) =
          Ico ((q+1)*step-W) (min (q+1) J+1) := by
        ext j
        simp [and_comm]
      rw [eq,Nat.card_Ico,min_comm]
    · intro i hi ne
      have qi : q+2 ≤ i := by have hh := (mem_Ico.mp hi).1; omega
      have exactQ : q=W/step := by dsimp only [q] at next ⊢; omega
      have strong : W<(q+1)*step := (Nat.div_lt_iff_lt_mul wp).mp (by omega)
      have width := Nat.mul_le_mul_right step qi
      rw [show q+2=(q+1)+1 by omega,Nat.add_mul,Nat.one_mul] at width
      apply sum_eq_zero
      intro j hj
      have jle := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right i J)
      rw [ite_eq_right (by omega)]
    · intro bad
      exact (bad (mem_Ico.mpr ⟨le_rfl,Nat.succ_lt_succ next⟩)).elim
  · rw [ite_eq_right next, show q=B by omega, Ico_self,sum_empty]

private theorem lex_loss_le (B J e k : ℕ) :
    SpreadLines.minSum (B+1) 1 (k*e) e (min k (min (J+1) (B+1))) ≤
      ∑ j ∈ range (J+1), min (B+1-j) ((k-j)*e) := by
  let m := min k (min (J+1) (B+1))
  have mj : m≤J+1 := (min_le_right _ _).trans (min_le_left _ _)
  refine (SpreadLines.minSum_le ..).trans ?_
  have eq (j : ℕ) : k*e-e*j=(k-j)*e := by
    rw [Nat.mul_comm k e,← Nat.mul_sub_left_distrib,Nat.mul_comm e (k-j)]
  simp only [Nat.one_mul,eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono mj) (by intros; exact Nat.zero_le _)

theorem lex_ge (B J e k : ℕ) :
    (∑ j ∈ range (J+1), ((B+1-j)-(k-j)*e)) ≤ lex B J e k := by
  have whole : (∑ j ∈ range (J+1), ((B+1-j)-(k-j)*e)) +
      (∑ j ∈ range (J+1), min (B+1-j) ((k-j)*e)) = size B J := by
    rw [size_eq,← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by omega)
  have paid := lex_loss_le B J e k
  unfold lex
  omega

theorem rect_lex (A h e k W B : ℕ) (s : Shape) (U : Fin 2 → ℕ)
    (wp : 0 < 131071-h) (ep : 0 < e) (layer : rectPower A h s W = k)
    (cap : ∀ j ≤ s.J, gradeWidth (131071-h) s.B W j ≤ B+1-j) :
    rectCapacity A h s e U (fun _ => 0) W ≤ lex B s.J e k*area U := by
  rw [← KoalaRect.rectCapacity_eq A h s e U (fun _ => 0) W wp ep]
  have slots (r : ℕ) : KoalaRect.rectSlots U (fun _ => 0) r = area U := by
    simp [KoalaRect.rectSlots,area]
  simp only [rectGrade,layer,slots]
  rw [← sum_mul]
  refine Nat.mul_le_mul_right _ ((sum_le_sum (fun j hj =>
    Nat.sub_le_sub_right (cap j (Nat.lt_succ_iff.mp (mem_range.mp hj))) _)).trans (lex_ge ..))

theorem rect_zero (A h e W : ℕ) (s : Shape) (U : Fin 2 → ℕ)
    (wp : 0 < 131071-h) (ep : 0 < e)
    (far : s.J+s.B/e+1 < rectPower A h s W) :
    rectCapacity A h s e U (fun _ => 0) W = 0 := by
  rw [← KoalaRect.rectCapacity_eq A h s e U (fun _ => 0) W wp ep]
  apply sum_eq_zero
  intro j hj
  have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have r : s.B/e < rectPower A h s W-j := by omega
  have gone := (Nat.div_lt_iff_lt_mul ep).mp r
  have cap : gradeWidth (131071-h) s.B W j ≤ s.B+1 := by unfold gradeWidth; omega
  unfold rectGrade
  dsimp only
  rw [Nat.sub_eq_zero_of_le (cap.trans (Nat.succ_le_of_lt gone)),Nat.zero_mul]

end Research6966.SpreadWindow

end Merged_R6966ProofSpreadWindow

-- merged module R6966ProofSpreadBucket
section Merged_R6966ProofSpreadBucket

set_option Elab.async false

namespace Research6966.SpreadBucket
open Finset
open K1_14 (Shape shapeSum)
open KoalaRect (rectDebit rectPower area)
open PadeCutoff (capacity excluded)

private theorem order_iff {A h W k:ℕ} {s:Shape} (hp:0<h) (hw:W<s.m*A) :
    rectPower A h s W=k+1 ↔
      s.m*A-2*h*(k+1)≤W ∧ W<s.m*A-2*h*k := by
  have a:=K1_14_4.power_threshold (s.m*A) (2*h) W 0 k hw (by omega)
  have b:=K1_14_4.power_threshold (s.m*A) (2*h) W 0 (k+1) hw (by omega)
  simp only [Nat.zero_add,Nat.sub_zero] at a b
  unfold rectPower
  omega

/-- There are at most two height units of cutoff for each Hasse order.
The cost function is indexed by positive orders. -/
theorem sum_by_order {s:Shape} {A h K scale:ℕ} (hp:0<h) (F cost:ℕ→ℕ)
    (live:∀ W<s.m*A,rectPower A h s W≤K →
      F W≤scale*cost (rectPower A h s W))
    (tail:∀ W<s.m*A,K<rectPower A h s W → F W=0) :
    ∑ W∈range (s.m*A),F W ≤ scale*(2*h)*(∑ k∈range K,cost (k+1)) := by
  let N:=s.m*A
  let power:=rectPower A h s
  have atW (W:ℕ) (hw:W<N) : F W ≤
      ∑ k∈range K, if power W=k+1 then scale*cost (k+1) else 0 := by
    by_cases high:K<power W
    · rw [tail W hw high];exact Nat.zero_le _
    · have one:0<power W:=Nat.add_pos_left Nat.one_pos _
      rw [sum_eq_single (power W-1)]
      · rw [Nat.sub_add_cancel one,if_pos rfl]
        exact live W hw (Nat.le_of_not_gt high)
      · intro j _ ne
        rw [if_neg (by omega)]
      · intro absent
        exact False.elim (absent (mem_range.mpr (by omega)))
  have count (k:ℕ) :
      (∑ W∈range N, if power W=k+1 then scale*cost (k+1) else 0) ≤
        (2*h)*(scale*cost (k+1)) := by
    rw [←sum_filter]
    have same : (range N).filter (fun W=>power W=k+1)=Ico (N-2*h*(k+1)) (N-2*h*k) := by
      ext W
      simp only [mem_filter,mem_range,mem_Ico]
      constructor
      · rintro ⟨hw,eq⟩
        exact (order_iff hp hw).mp eq
      · intro bounds
        have hw:W<N:=bounds.2.trans_le (Nat.sub_le ..)
        exact ⟨hw,(order_iff hp hw).mpr bounds⟩
    rw [same,sum_const,Nat.card_Ico,nsmul_eq_mul]
    apply Nat.mul_le_mul_right
    change N-2*h*k-(N-2*h*(k+1))≤2*h
    rw [Nat.mul_succ]
    omega
  calc
    _ ≤ ∑ W∈range N, ∑ k∈range K, if power W=k+1 then scale*cost (k+1) else 0 :=
      sum_le_sum fun W hw=>atW W (mem_range.mp hw)
    _ = _ := sum_comm
    _ ≤ ∑ k∈range K,(2*h)*(scale*cost (k+1)) := sum_le_sum fun k _=>count k
    _ = _ := by simp only [←mul_sum];ring

theorem sum_capacity {s:Shape} {A h e a n K:ℕ} {U:Fin 2→ℕ}
    (hp:0<h) (cost:ℕ→ℕ)
    (live:∀ W<s.m*A,rectPower A h s W≤K →
      capacity A h e a n s U W≤area U*cost (rectPower A h s W))
    (tail:∀ W<s.m*A,K<rectPower A h s W → capacity A h e a n s U W=0) :
    ∑ W∈range (s.m*A),capacity A h e a n s U W ≤
      area U*(2*h)*(∑ k∈range K,cost (k+1)) := sum_by_order hp _ cost live tail

def raw (s:Shape) (A h:ℕ) := shapeSum s (fun q j=>s.m*A+j-q*(131071-h))
def slope (s:Shape) := shapeSum s (fun q _=>q)

theorem raw_affine {s:Shape} {A lo h:ℕ} (left:lo≤h) (endH:h≤131071)
    (full:s.B*(131071-lo)≤s.m*A) : raw s A h=raw s A lo+(h-lo)*slope s := by
  unfold raw slope shapeSum
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro j _
  have bound: q*(131071-lo)≤s.m*A:=(Nat.mul_le_mul_right _ (by have:=mem_range.mp hq;omega)).trans full
  have steps : (131071-h)+(h-lo)=131071-lo := by omega
  have e : q*(131071-h)+(h-lo)*q=q*(131071-lo) := by
    rw [Nat.mul_comm (h-lo) q,←Nat.mul_add,steps]
  omega

theorem affine_pos {C V B P lo hi h:ℕ} (left:lo≤h) (right:h≤hi)
    (first:P+lo*B<C) (last:P+hi*B<C+(hi-lo)*V) : P+h*B<C+(h-lo)*V := by
  have split1 : h*B=lo*B+(h-lo)*B := by rw [←Nat.add_mul,show lo+(h-lo)=h by omega]
  have split2 : hi*B=h*B+(hi-h)*B := by rw [←Nat.add_mul,show h+(hi-h)=hi by omega]
  have split3 : (hi-lo)*V=(h-lo)*V+(hi-h)*V := by rw [←Nat.add_mul,show (h-lo)+(hi-h)=hi-lo by omega]
  rcases le_total B V with b|v
  · have := Nat.mul_le_mul_left (h-lo) b
    omega
  · have := Nat.mul_le_mul_left (hi-h) v
    omega

/-- A capacity bound shared by a whole height interval needs two scalar
rank comparisons, since the full physical bank is affine throughout it. -/
theorem excluded_of_endpoints {s:Shape} {A e a n nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (cap:∑ W∈range (s.m*A),capacity A h e a n s U W≤area U*(2*h)*sum)
    (first:rectDebit lo nodes moment U+area U*(2*lo)*sum<area U*raw s A lo)
    (last:rectDebit hi nodes moment U+area U*(2*hi)*sum<area U*raw s A hi) :
    excluded A h e a n s U nodes moment := by
  let B:=(U 0+U 1+2)*moment+2*area U*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+area U*(2*t)*sum=area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : area U*raw s A t =
      area U*raw s A lo+(t-lo)*(area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  unfold excluded
  apply (Nat.add_le_add_left cap _).trans_lt
  change rectDebit h nodes moment U+area U*(2*h)*sum<area U*raw s A h
  rwa [charge,supply h left right]

end Research6966.SpreadBucket

end Merged_R6966ProofSpreadBucket

-- merged module R6966ProofSpreadInterval
section Merged_R6966ProofSpreadInterval

set_option Elab.async false

namespace Research6966.SpreadInterval
open Finset
open K1_14 (Shape)
open K1_14_4 (gradeWidth)
open KoalaRect (area rectPower rectDebit)
open PadeCutoff (capacity)
open HelperWindowPrefix (volume)
open HelperWindowGrouping (sumCount sumCount_eq)
set_option maxHeartbeats 1100000

abbrev D : ℕ := 131071

def maxOrder (s : Shape) (e : ℕ) : ℕ := s.J+s.B/e+1

def upperCut (N h k : ℕ) : ℕ := N-2*h*(k-1)-1

def lowerBox (B N h k : ℕ) : ℕ := min B ((N-2*h*k)/(D-h))

def upperBox (B J N h k : ℕ) : ℕ := min B ((upperCut N h k+J)/(D-h))

def cost (s : Shape) (A e a n lo hi k : ℕ) : ℕ :=
  let N := s.m*A
  let B := upperBox s.B s.J N hi k
  let L := lowerBox s.B N lo k
  let W := SpreadWindow.boundary s.B s.J (D-hi) (upperCut N hi k)
  min (SpreadWindow.lex B s.J e k) (W-SpreadGain.lower L s.J a n k)

def costSum (s : Shape) (A e a n lo hi : ℕ) : ℕ :=
  sumCount (fun r => cost s A e a n lo hi (r+1)) (maxOrder s e)

def Positive (s : Shape) (A e a n nodes moment lo hi : ℕ) (U : Fin 2 → ℕ) : Prop :=
  let sums := costSum s A e a n lo hi
  rectDebit lo nodes moment U+area U*(2*lo)*sums < area U*volume (s.m*A) s.B s.J (D-lo) ∧
    rectDebit hi nodes moment U+area U*(2*hi)*sums < area U*volume (s.m*A) s.B s.J (D-hi)

instance (s : Shape) (A e a n nodes moment lo hi : ℕ) (U : Fin 2 → ℕ) :
    Decidable (Positive s A e a n nodes moment lo hi U) := by unfold Positive; infer_instance

private theorem payment_mono {q c lo hi : ℕ} (within : hi ≤ D) (step : lo ≤ hi) (rich : c ≤ q) :
    q*(D-hi)+hi*c ≤ q*(D-lo)+lo*c := by
  have equation : D-lo=(D-hi)+(hi-lo) := by omega
  have offset : hi*c=lo*c+(hi-lo)*c := by rw [← Nat.add_mul,Nat.add_sub_of_le step]
  have sparse : (hi-lo)*c ≤ q*(hi-lo) := by
    rw [Nat.mul_comm q]; exact Nat.mul_le_mul_left _ rich
  rw [equation,Nat.mul_add,offset]
  omega

private theorem payment_base {c h : ℕ} (ch : h≤D) : c*(D-h)+h*c=D*c := by
  rw [Nat.mul_comm h c,← Nat.mul_add,Nat.sub_add_cancel ch,Nat.mul_comm]

theorem cash_bound {N h hi W k q j : ℕ} (bound : 2*D*k<N)
    (high : hi<D) (height : h≤hi) (inside : W+2*h*(k-1)<N)
    (weight : q*(D-h)≤W+j) :
    q*(D-hi)≤upperCut N hi k+j := by
  let r := 2*(k-1)
  have inside' : W+h*r<N := by dsimp only [r]; rwa [show h*(2*(k-1))=2*h*(k-1) by ring]
  have final : q*(D-hi)+hi*r<N+j := by
    by_cases big : r≤q
    · have bill := payment_mono high.le height big
      omega
    · have low : q≤r := by omega
      have step := Nat.mul_le_mul_right (D-hi) low
      have base := payment_base (c:=r) high.le
      have top : D*r<N := by
        have rail : D*r≤2*D*k := by
          rw [show 2*D*k=D*(2*k) by ring]
          exact Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
        exact rail.trans_lt bound
      omega
  unfold upperCut
  have cut : hi*r=2*hi*(k-1) := by dsimp [r];ring
  rw [cut] at final
  have hfit : 2*hi*(k-1)<N := by
    have p : 2*hi*(k-1) ≤ 2*D*k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 high.le) (Nat.sub_le _ _)
    exact p.trans_lt bound
  omega

private theorem b_lower {B N lo h hi k : ℕ} (height : lo≤h) (right : h≤hi) (hiD : hi<D)
    (bound : 2*D*k<N) : lowerBox B N lo k≤lowerBox B N h k := by
  let t := (N-2*lo*k)/(D-lo)
  have lp : 0<D-lo := by omega
  have hp : 0<D-h := by omega
  have first : 2*k * (D-lo)+lo*(2*k)=2*D*k := by
    rw [payment_base (by omega : lo≤D)]
    ring
  have paid : t*(D-lo)≤N-2*lo*k := Nat.div_mul_le_self .. 
  have meaningful : 2*k≤t := by
    apply (Nat.le_div_iff_mul_le lp).mpr
    have equal : lo*(2*k)=2*lo*k := by ring
    omega
  have atLo : t*(D-lo)+lo*(2*k)≤N := by
    have fit : 2*lo*k≤N := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (by omega : lo≤D))).trans bound.le
    have equal : lo*(2*k)=2*lo*k := by ring
    omega
  have atH := (payment_mono (by omega : h≤D) height meaningful).trans atLo
  have ht : t≤(N-2*h*k)/(D-h) := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [show h*(2*k)=2*h*k by ring] at atH
    omega
  exact min_le_min le_rfl ht

theorem grade_upper {s : Shape} {A h hi W k : ℕ} (bound : 2*D*k<s.m*A)
    (high : hi<D) (height : h≤hi) (inside : W+2*h*(k-1)<s.m*A) :
    ∀ j≤s.J, gradeWidth (D-h) s.B W j ≤ upperBox s.B s.J (s.m*A) hi k+1-j := by
  intro j hj
  let b := min s.B ((W+j)/(D-h))
  have hpos : 0<D-h := by omega
  have hipos : 0<D-hi := by omega
  have fit : b*(D-h)≤W+j := (Nat.le_div_iff_mul_le hpos).mp (min_le_right ..)
  have lease := (cash_bound bound high height inside fit).trans (Nat.add_le_add_left hj _)
  have qb : b≤upperBox s.B s.J (s.m*A) hi k :=
    le_min (min_le_left _ _) ((Nat.le_div_iff_mul_le hipos).mpr lease)
  unfold gradeWidth
  rw [show min (s.B+1) ((W+j)/(D-h)+1)=b+1 by dsimp only [b];omega]
  exact Nat.sub_le_sub_right (Nat.succ_le_succ qb) _

private theorem window_upper {s : Shape} {A h hi W k : ℕ} (bound : 2*D*k<s.m*A)
    (high : hi<D) (height : h≤hi) (inside : W+2*h*(k-1)<s.m*A)
    (narrow : s.J<D-hi) :
    (PadeFiltered.physicalWindow s.B s.J (D-h) W).card ≤
      SpreadWindow.boundary s.B s.J (D-hi) (upperCut (s.m*A) hi k) := by
  have wp : 0<D-h := by omega
  have wip : 0<D-hi := by omega
  rw [SpreadWindow.boundary_eq _ _ _ _ narrow]
  apply card_le_card
  intro t mem
  obtain ⟨insideBox,fit⟩ := mem_filter.mp mem
  apply mem_filter.mpr
  refine ⟨insideBox, ?_⟩
  apply (SpreadWindow.weight_iff (D-hi) t.1 t.2 _ wip).mpr
  exact cash_bound bound high height inside
    ((SpreadWindow.weight_iff (D-h) t.1 t.2 W wp).mp fit)

private theorem cost_at {s : Shape} {A h e a n lo hi W : ℕ} (U : Fin 2 → ℕ)
    (hp : 0<h) (left : lo≤h) (right : h≤hi) (hiD : hi<D) (narrow : s.J<D-hi)
    (ap : 0<a) (ep : 0<e) (full : 2*D*maxOrder s e<s.m*A)
    (hw : W<s.m*A) (valid : rectPower A h s W≤maxOrder s e) :
    capacity A h e a n s U W ≤ area U*cost s A e a n lo hi (rectPower A h s W) := by
  let k := rectPower A h s W
  have kp : 0<k := (show 0<1 by decide).trans_le (Nat.le_add_right _ _)
  have money : 2*D*k<s.m*A := (Nat.mul_le_mul_left _ valid).trans_lt full
  have radius : W+2*h*(k-1)<s.m*A := by
    have guard := K1_14_4.power_threshold (s.m*A) (2*h) W 0 (k-1) hw (by omega)
    simp only [Nat.zero_add,Nat.sub_zero] at guard
    exact guard.mp (show k-1<k by omega)
  have b_le := b_lower left right hiD money (B:=s.B)
  have graph := SpreadGain.lower_le _ _ s.J a n k ap b_le
  have box := window_upper money hiD right radius narrow
  have wp : 0 < D-h := by omega
  have lexical := SpreadWindow.rect_lex A h e k W _ s U wp ep rfl
    (grade_upper money hiD right radius)
  let L := SpreadWindow.lex (upperBox s.B s.J (s.m*A) hi k) s.J e k
  let G := SpreadWindow.boundary s.B s.J (D-hi) (upperCut (s.m*A) hi k)-
    SpreadGain.lower (lowerBox s.B (s.m*A) lo k) s.J a n k
  change capacity A h e a n s U W≤area U*min L G
  have graphCap :
      ((PadeFiltered.physicalWindow s.B s.J (D-h) W).card-
        PadeRank.gain a n k (lowerBox s.B (s.m*A) h k+1) (s.J+1))*area U ≤ G*area U := by
    apply Nat.mul_le_mul_right
    exact (Nat.sub_le_sub_right box _).trans (Nat.sub_le_sub_left graph _)
  rcases le_total L G with le|le
  · rw [min_eq_left le,Nat.mul_comm]
    exact (min_le_left _ _).trans lexical
  · rw [min_eq_right le,Nat.mul_comm]
    exact (min_le_right _ _).trans graphCap

/-- Every group of constant Hasse order has a common capacity bound at
all heights in the interval. The initial and final scalar comparisons
therefore exclude the actual native graph at every such height. -/
theorem excluded {s : Shape} {A e a n nodes moment lo hi h : ℕ} {U : Fin 2 → ℕ}
    (lp : 0<lo) (left : lo≤h) (right : h≤hi) (hiD : hi<D) (narrow : s.J<D-hi)
    (ap : 0<a) (ep : 0<e) (wide : s.B*(D-lo)≤s.m*A) (full : 2*D*maxOrder s e<s.m*A)
    (cert : Positive s A e a n nodes moment lo hi U) :
    PadeCutoff.excluded A h e a n s U nodes moment := by
  have hp := lp.trans_le left
  have cap := SpreadBucket.sum_capacity (s:=s) (A:=A) (e:=e) (a:=a) (n:=n)
    (U:=U) (K:=maxOrder s e) hp (cost s A e a n lo hi)
    (fun W hw valid => cost_at U hp left right hiD narrow ap ep full hw valid)
    (by
      intro W _ far
      have wp : 0 < D-h := by omega
      have z := SpreadWindow.rect_zero A h e W s U wp ep far
      simp [capacity,z])
  have rlo : volume (s.m*A) s.B s.J (D-lo) = SpreadBucket.raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [SpreadBucket.raw,Nat.mul_comm (D-lo)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = SpreadBucket.raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [SpreadBucket.raw,Nat.mul_comm (D-hi)]
  have fast : ∑ W ∈ range (s.m*A), capacity A h e a n s U W ≤ area U*(2*h)*costSum s A e a n lo hi := by
    simpa only [costSum,sumCount_eq] using cap
  exact SpreadBucket.excluded_of_endpoints left right hiD.le wide fast
    (cert.1.trans_eq (congrArg (area U*·) rlo)) (cert.2.trans_eq (congrArg (area U*·) rhi))

end Research6966.SpreadInterval

end Merged_R6966ProofSpreadInterval
