import ProximityPrize.SubmissionBinaryLower.MissedInterpolation
import ProximityPrize.SubmissionBinaryLower.LocalMoments
set_option Elab.async false

-- merged module InterpolationPrice
section Merged_InterpolationPrice
set_option Elab.async false

/-! Convert the actual extra row and column dimensions into the two
charges used in the Table 4 inequalities. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice
open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402ExceptionalSystem B6402JointMissSystem B6402RegularSystem B6402QuotientDimension
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

def regularCost (J s m b : ℕ) := b*(J+s-2*m+1)+b*(b-1)
def exceptionalCost (s b : ℕ) := 2*b*(s+1)+3*b*(b-1)

private theorem sum_charge (s b : ℕ) : (∑ i ∈ Finset.range b, (s+3*i+1)*2)=exceptionalCost s b := by
  calc _ = ∑ i ∈ Finset.range b,(2*(s+1)+3*(i*2)) := Finset.sum_congr rfl (fun i _ => by ring)
       _ = _ := by
         rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,←Finset.mul_sum,
           ←Finset.sum_mul,Finset.sum_range_id_mul_two]; unfold exceptionalCost; ring

theorem bad_price (J s T H b : ℕ) (hJ : 2≤J) (hT : H≤T) :
    (∑ i : Fin b,(testBox s J T H i).card) ≤
    (∑ i : Fin b,(auxBox s J T H 2 i).card) + exceptionalCost s b*(T+1+(J+16*b+2)*H) := by
  let rate := T+1+(J+16*b+2)*H
  have h (i : Fin b) :
      (testBox s J T H i).card≤(auxBox s J T H 2 i).card + ((s+3*i.val+1)*2)*rate := by
    simp only [testBox,auxBox,card_box]
    have he := exceptional_layer (J+5*i.val) J 2 T i.val b H le_rfl (by omega) hT i.isLt.le le_rfl
    have hrate := Nat.mul_le_mul_left (s+3*i.val+1) he
    simpa only [rate,mul_add,mul_assoc] using hrate
  have hi := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin b))) => h i)
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at hi
  have hsum : (∑ i : Fin b,(s+3*i.val+1)*2)=exceptionalCost s b :=
    (Fin.sum_univ_eq_sum_range (fun i => (s+3*i+1)*2) b).trans (sum_charge s b)
  rwa [hsum] at hi

theorem extra_price (R B : Type*) [Fintype R] [Fintype B] (s m b J T H : ℕ)
    (hJ : 2≤J) (hT : H≤T) (hm : 2*m≤J+s) (hb : b≤m) :
    Fintype.card (Targets R B s m b J T H) ≤ Fintype.card (Columns B s J T H b (fun _=>2))+
      Fintype.card R*(regularCost J s m b*(T+s*H+1))+
      Fintype.card B*(exceptionalCost s b*(T+1+(J+16*b+2)*H)) := by
  rw [Fintype.card_sum,Fintype.card_prod,card_tests _ _ _ _ _ hm hb]
  simp only [Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have h := Nat.mul_le_mul_left (Fintype.card B) (bad_price J s T H b hJ hT)
  rw [Nat.mul_add] at h
  unfold regularCost; omega

end ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice

end Merged_InterpolationPrice

-- merged module DimensionBudget
section Merged_DimensionBudget
set_option Elab.async false

/-! Exact graded dimensions and a sufficient scalar budget for the
combined regular and exceptional interpolation map. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget
open B6401ContactKerD B6401QuotInterp B6402QuotientSpace B6402PrimarySystem B6402Moments
open B6402JointMissSystem B6402LocalMoments B6402InterpolationPrice
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def gMoment (w W s : ℕ) := yWeightSumClosed w W s+globalSlope w W s
noncomputable section

def fmSumTo (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => Nat.add acc (f k)) n

theorem fmSum_eq (f : ℕ → ℕ) (n : ℕ) : ∑ k ∈ Finset.range n, f k = fmSumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; rfl

theorem fm_cond_ite (a b x y : ℕ) :
    (if a ≤ b then x else y) = cond (Nat.ble a b) x y := by
  by_cases h : a ≤ b
  · simp only [h, ite_true, Nat.ble_eq_true_of_le h]; rfl
  · simp only [h, ite_false]
    have : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]; rfl

-- varsKerDExact
def fmE1 (wY W k r : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
    (Nat.sub
      (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
        (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
      (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
        (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
    0

def fmE (wY W s : ℕ) : ℕ :=
  fmSumTo (fun k =>
    Nat.add (cond (Nat.ble k s) (fmE1 wY W k 0) 0)
            (cond (Nat.ble (Nat.add k 1) s) (fmE1 wY W k 1) 0)) (Nat.add s 1)

theorem fmE_eq (wY W s : ℕ) : varsKerDExact wY W s = fmE wY W s := by
  unfold varsKerDExact fmE
  rw [fmSum_eq]
  congr 1; funext k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [fm_cond_ite, fmE1]
  rfl


theorem fm_cond_ite_and (a b c d x : ℕ) :
    (if a ≤ b ∧ c ≤ d then x else 0) = cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0 := by
  rw [← fm_cond_ite, ← fm_cond_ite]
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d <;> simp [h1, h2]

theorem fm_min (a b : ℕ) : min a b = cond (Nat.ble a b) a b := by
  rw [← fm_cond_ite]; by_cases h : a ≤ b <;> simp [h] <;> omega

-- yWeightSumClosed
def fmYB (wY rem r : ℕ) : ℕ :=
  Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1) (Nat.add (Nat.div rem 2) 1))
      (Nat.div (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) 2)))
    (Nat.sub (Nat.mul (Nat.mul (Nat.div rem (Nat.mul 2 wY)) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div rem 2) 1))
      (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1))
        (Nat.add (Nat.mul 2 (Nat.div rem (Nat.mul 2 wY))) 1)) 3))

def fmY1 (wY W k r : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
    (fmYB wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0

def fmY (wY W s : ℕ) : ℕ :=
  fmSumTo (fun k =>
    Nat.add (cond (Nat.ble k s) (fmY1 wY W k 0) 0)
            (cond (Nat.ble (Nat.add k 1) s) (fmY1 wY W k 1) 0)) (Nat.add s 1)

theorem fmY_eq (wY W s : ℕ) : yWeightSumClosed wY W s = fmY wY W s := by
  unfold yWeightSumClosed fmY
  rw [fmSum_eq]
  congr 1; funext k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [fm_cond_ite, fmY1, fmYB, yWeightSumBlock]
  rfl

-- globalSlope
def fmS1 (w W k r : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
    (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
        (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
      (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
        (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0

def fmS (w W s : ℕ) : ℕ :=
  fmSumTo (fun k =>
    Nat.add (cond (Nat.ble k s) (fmS1 w W k 0) 0)
            (cond (Nat.ble (Nat.add k 1) s) (fmS1 w W k 1) 0)) (Nat.add s 1)

theorem fmS_eq (w W s : ℕ) : globalSlope w W s = fmS w W s := by
  unfold B6402Moments.globalSlope fmS
  rw [fmSum_eq]
  congr 1; funext k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [fm_cond_ite_and, fm_cond_ite, fmS1]
  rfl

def fmG (w W s : ℕ) : ℕ := Nat.add (fmY w W s) (fmS w W s)

theorem fmG_eq (w W s : ℕ) : gMoment w W s = fmG w W s := by
  unfold gMoment fmG
  rw [fmY_eq, fmS_eq]; rfl

theorem fm_bridgeEG (w W s A B : ℕ) (hA : fmE w W s = A) (hB : fmG w W s = B) :
    varsKerDExact w W s = A ∧ gMoment w W s = B := by
  rw [fmE_eq, fmG_eq]; exact ⟨hA, hB⟩

-- rankKerD
def fmR (m s : ℕ) : ℕ :=
  fmSumTo (fun q =>
    Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
      (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
      (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
    (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)

theorem fmR_eq (m s : ℕ) : rankKerD m s = fmR m s := by
  unfold rankKerD fmR
  rw [fm_min, fmSum_eq]
  simp only [fm_cond_ite]
  rfl

-- localMoment
def fmBasic (q n : ℕ) : ℕ :=
  Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def fmHigh (q n k : ℕ) : ℕ :=
  Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
    (Nat.mul k (Nat.mul n (Nat.sub n 1)))

def fmL (m s : ℕ) : ℕ :=
  fmSumTo (fun q =>
    Nat.add (Nat.add (fmBasic q (Nat.sub m q))
      (cond (Nat.ble (Nat.add q 1) s) (fmBasic (Nat.add q 1) (Nat.sub m q)) 0))
      (cond (Nat.ble (Nat.add q 2) s) (fmHigh q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
    (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)

theorem fmL_eq (m s : ℕ) : localMoment m s = fmL m s := by
  unfold localMoment fmL
  rw [fm_min, fmSum_eq]
  simp only [fm_cond_ite, basic, high, fmBasic, fmHigh, pow_succ, pow_zero, one_mul]
  rfl

theorem fm_bridgeRL (m s A B : ℕ) (hA : fmR m s = A) (hB : fmL m s = B) :
    rankKerD m s = A ∧ localMoment m s = B := by
  rw [fmR_eq, fmL_eq]; exact ⟨hA, hB⟩

-- varsKerDUpperQ at a natural-number argument, scaled by 8 * wY
def fmU1 (w n k r : ℕ) : ℕ :=
  Nat.add (Nat.add
    (Nat.mul (Nat.sub (Nat.add n w) (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)))
             (Nat.sub (Nat.add n w) (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))))
    (Nat.mul 4 (Nat.sub n (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)))))
    (Nat.mul 8 w)

def fmU (w n s : ℕ) : ℕ :=
  fmSumTo (fun k =>
    Nat.add (cond (Nat.ble k s) (fmU1 w n k 0) 0)
            (cond (Nat.ble (Nat.add k 1) s) (fmU1 w n k 1) 0)) (Nat.add s 1)

theorem fmU_term (w n c : ℕ) (hw : 0 < w) :
    (max 0 (((n : ℕ) : ℚ) - (c : ℚ) + (w : ℚ))) * (max 0 (((n : ℕ) : ℚ) - (c : ℚ) + (w : ℚ))) / (8 * (w : ℚ))
      + max 0 (((n : ℕ) : ℚ) - (c : ℚ)) / (2 * (w : ℚ)) + 1
    = (((n + w - c) * (n + w - c) + 4 * (n - c) + 8 * w : ℕ) : ℚ) / (8 * (w : ℚ)) := by
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have h1 : max 0 (((n : ℕ) : ℚ) - (c : ℚ) + (w : ℚ)) = ((n + w - c : ℕ) : ℚ) := by
    by_cases h : c ≤ n + w
    · rw [Nat.cast_sub h]; push_cast
      have : (c : ℚ) ≤ n + w := by exact_mod_cast h
      rw [max_eq_right (by linarith)]; ring
    · have h' : ((n + w : ℕ) : ℚ) < c := by exact_mod_cast (by omega : n + w < c)
      rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast at h' ⊢
      exact max_eq_left (by linarith)
  have h0 : max 0 (((n : ℕ) : ℚ) - (c : ℚ)) = ((n - c : ℕ) : ℚ) := by
    by_cases h : c ≤ n
    · rw [Nat.cast_sub h]
      have : (c : ℚ) ≤ n := by exact_mod_cast h
      exact max_eq_right (by linarith)
    · have h' : (n : ℚ) < c := by exact_mod_cast (by omega : n < c)
      rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast
      exact max_eq_left (by linarith)
  rw [h1, h0]; push_cast
  field_simp
  ring

theorem fmU_eq (w n s : ℕ) (hw : 0 < w) :
    varsKerDUpperQ w (n : ℚ) s = (fmU w n s : ℚ) / (8 * (w : ℚ)) := by
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have key : fmU w n s = ∑ k ∈ Finset.range (s + 1), ∑ r ∈ Finset.range 2,
      if k + r ≤ s then
        (n + w - (k * (w - 1) + r * w)) * (n + w - (k * (w - 1) + r * w)) + 4 * (n - (k * (w - 1) + r * w)) + 8 * w
      else 0 := by
    unfold fmU
    rw [← fmSum_eq]
    apply Finset.sum_congr rfl; intro k _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [fm_cond_ite, fmU1]
    rfl
  rw [key]; unfold varsKerDUpperQ
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro r _
  split_ifs
  · have := fmU_term w n (k * (w - 1) + r * w) hw
    push_cast at this ⊢
    exact this
  · simp

theorem fm_bridgeU (w n s a b : ℕ) (hw : 0 < w) (hb : 0 < b)
    (h : fmU w n s * b = a * (8 * w)) :
    varsKerDUpperQ w (n : ℚ) s = (a : ℚ) / (b : ℚ) := by
  rw [fmU_eq w n s hw]
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_eq_div_iff (by positivity) hb'.ne']
  exact_mod_cast (by simpa [mul_comm, mul_left_comm, mul_assoc] using h : fmU w n s * b = a * (8 * w))

end

def sourceSize (w W s q T : ℕ) : ℤ :=
  (varsKerDExact w W s : ℤ)*(T+1)-(q : ℤ)*gMoment w W s
def localSize (m s q T : ℕ) : ℤ :=
  (rankKerD m s : ℤ)*(T+1)-(q : ℤ)*localMoment m s

theorem sourceSize_eq (w W s q T : ℕ) (hw : 1<w) (cap : q*(W/(w-1))≤T+1) :
    (Fintype.card (Slots w W s q T) : ℤ)=sourceSize w W s q T := by
  have h := global_dim w W s q T hw cap
  rw [global_moment _ _ _ (by omega)] at h
  have he := congrArg (fun n : ℕ => (n:ℤ)) h
  push_cast at he
  unfold sourceSize gMoment
  push_cast
  linarith only [he]

theorem localSize_eq (m s q T : ℕ) (cap : q*(s+2*m)≤T+1) :
    (Fintype.card (Seeds m s q T) : ℤ)=localSize m s q T := by
  have h := local_dim m s q T cap
  rw [local_moment] at h
  have he := congrArg (fun n : ℕ => (n:ℤ)) h
  push_cast at he
  unfold localSize
  linarith only [he]

theorem surplus {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]
    (w W WF s q T H m2 b J : ℕ) (m k : I → ℕ) (hw : 1<w) (hT : H≤T)
    (hc : q*(W/(w-1))≤T-H+1) (hl : ∀ i,q*(s+2*m i)≤T-H+1)
    (hJ : 2≤J) (hm : 2*m2≤J+s) (hb : b≤m2)
    (budget :
      (∑ i,(localSize (m i) s q T - localSize (m i-k i) (s-1) q (T-H))) +
      (Fintype.card R : ℤ)*(regularCost J s m2 b*(T+s*H+1) : ℕ) +
      (Fintype.card B : ℤ)*(exceptionalCost s b*(T+1+(J+16*b+2)*H) : ℕ) <
      sourceSize w W s q T-sourceSize w (W-WF) (s-1) q (T-H)) :
    (∑ i,Fintype.card (Seeds (m i) s q T))+Fintype.card (Targets R B s m2 b J T H)+
      Fintype.card (Slots w (W-WF) (s-1) q (T-H)) <
      Fintype.card (Slots w W s q T)+(∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
      Fintype.card (Columns B s J T H b (fun _=>2)) := by
  have hg := sourceSize_eq w W s q T hw (by omega)
  have hc' := sourceSize_eq w (W-WF) (s-1) q (T-H) hw
    ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans hc)
  have h1 (i : I) := localSize_eq (m i) s q T (by have := hl i; omega)
  have h2 (i : I) := localSize_eq (m i-k i) (s-1) q (T-H)
    ((Nat.mul_le_mul_left q (by omega : s-1+2*(m i-k i)≤s+2*m i)).trans (hl i))
  have hcost := extra_price R B s m2 b J T H hJ hT hm hb
  have hi := (Int.ofNat_le.mpr hcost)
  rw [Finset.sum_sub_distrib] at budget
  simp_rw [←h1,←h2] at budget
  rw [←hg,←hc'] at budget
  apply Int.ofNat_lt.mp
  push_cast at hi ⊢
  push_cast at budget
  linarith only [hi,budget]

end ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget

end Merged_DimensionBudget

-- merged module ProfileCosts
section Merged_ProfileCosts
set_option Elab.async false

/-! Replace individual local orders by the four Table 4 bins and their
total order above three, including the seed-degree terms in the local cost. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts
open B6401ContactKerD B6401QuotInterp B6402FilteredJets B6402Moments
open B6402LocalMoments B6402DimensionBudget
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem moment_mono {m n : ℕ} (hm : m≤n) (s : ℕ) : localMoment m s≤localMoment n s := by
  rw [←local_moment,←local_moment,Finset.sum_coe_sort,Finset.sum_coe_sort]
  apply Finset.sum_le_sum_of_subset
  rintro ⟨u,j,a,b⟩ h
  have hi := (mem_localBasisFinset_iff m s u j a b).mp h
  exact (mem_localBasisFinset_iff n s u j a b).mpr ⟨hi.1,by omega,hi.2.2⟩

theorem global_moment_mono (w W W' s : ℕ) (hw : 0<w) (he : W≤W') :
    gMoment w W s≤gMoment w W' s := by
  unfold gMoment
  rw [←global_moment _ _ _ hw,←global_moment _ _ _ hw,Finset.sum_coe_sort,Finset.sum_coe_sort]
  apply Finset.sum_le_sum_of_subset
  rintro ⟨k,r,b,a⟩ h
  have hi := (mem_kerDIdxFinset_iff w W s hw k r b a).mp h
  exact (mem_kerDIdxFinset_iff w W' s hw k r b a).mpr ⟨hi.1,hi.2.1,hi.2.2.trans he⟩

def fee (m s q T H k : ℕ) : ℤ := localSize m s q T-localSize (m-k) (s-1) q (T-H)
def inc (m s T : ℕ) : ℤ := (rankKerD (m-2) (s-1)-rankKerD (m-3) (s-1) : ℕ)*(T+1 : ℤ)

theorem fee_formula (m s q T H k : ℕ) (ht : H≤T) :
    fee m s q T H k =
     ((rankKerD m s : ℤ)-rankKerD (m-k) (s-1))*(T+1)+(H:ℤ)*rankKerD (m-k) (s-1)-
      (q:ℤ)*((localMoment m s:ℤ)-localMoment (m-k) (s-1)) := by
  unfold fee localSize; rw [Nat.cast_sub ht]; ring

theorem tail (m s q T H k : ℕ) (ht : H≤T) (hk : 3≤k) :
    fee m s q T H k ≤ fee m s q T H 3 + (k-3 : ℕ)*inc m s T := by
  let R (i:ℕ) := rankKerD (m-i) (s-1)
  have htop (i : ℕ) : R i≤rankKerD m s := (rankKerD_mono_left (s-1) (Nat.sub_le _ _)).trans (rankKerD_mono_right m (Nat.sub_le _ _))
  have hr : R k≤R 3 := rankKerD_mono_left _ (by omega)
  have hs : R 3≤R 2 := rankKerD_mono_left _ (by omega)
  have b := rankKerD_diff_le_linear_tail m s 1 3 k (by decide) hk
  change rankKerD m s - R k ≤ rankKerD m s - R 3 + (k-3)*((rankKerD m s-R 3)-(rankKerD m s-R 2)) at b
  have he : (rankKerD m s-R 3)-(rankKerD m s-R 2)=R 2-R 3 := by have := htop 2; omega
  rw [he] at b
  have hb := Int.ofNat_le.mpr b
  push_cast [Nat.cast_sub (htop k),Nat.cast_sub (htop 3),Nat.cast_sub hs] at hb
  have rle := Int.ofNat_le.mpr hr
  have ml := Int.ofNat_le.mpr (moment_mono (by omega : m-k≤m-3) (s-1))
  rw [fee_formula _ _ _ _ _ _ ht,fee_formula _ _ _ _ _ _ ht]
  unfold inc; rw [Nat.cast_sub hs]
  dsimp only [R] at hb rle
  have hT : (0:ℤ)≤T+1 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hb hT,
    mul_le_mul_of_nonneg_left rle (Int.natCast_nonneg H),
    mul_le_mul_of_nonneg_left ml (Int.natCast_nonneg q)]

end ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts

end Merged_ProfileCosts

-- merged module OrderProfile
section Merged_OrderProfile
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402OrderProfile
open B6402ProfileCosts
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type*} [Fintype I]

noncomputable def count (k : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => min (k i) 3=j).card
def totalExcess (k : I → ℕ) := ∑ i,(k i-3)
def primaryOrder (m b k : ℕ) := if k=2 then m else m-b

private theorem weighted_count (k : I → ℕ) (j : ℕ) (c : ℤ) :
    (∑ i,if min (k i) 3=j then c else 0)=(count k j:ℤ)*c := by
  rw [←Finset.sum_filter]
  simp [count,smul_eq_mul]

theorem sum_fees (k : I → ℕ) (m b s q T H : ℕ) (ht : H≤T) :
    (∑ i,fee (primaryOrder m b (k i)) s q T H (k i)) ≤
      (count k 0:ℤ)*fee (m-b) s q T H 0+(count k 1:ℤ)*fee (m-b) s q T H 1+
      (count k 2:ℤ)*fee m s q T H 2+(count k 3:ℤ)*fee (m-b) s q T H 3+
      (totalExcess k:ℤ)*inc (m-b) s T := by
  have point (i : I) : fee (primaryOrder m b (k i)) s q T H (k i) ≤
      (if min (k i) 3=0 then fee (m-b) s q T H 0 else 0)+
      (if min (k i) 3=1 then fee (m-b) s q T H 1 else 0)+
      (if min (k i) 3=2 then fee m s q T H 2 else 0)+
      (if min (k i) 3=3 then fee (m-b) s q T H 3 else 0)+
      (k i-3:ℕ)*inc (m-b) s T := by
    rcases (show k i=0 ∨ k i=1 ∨ k i=2 ∨ 3≤k i by omega) with e|e|e|e
    · simp [e,primaryOrder]
    · simp [e,primaryOrder]
    · simp [e,primaryOrder]
    · have ne : k i≠2 := by omega
      simpa [primaryOrder,ne,Nat.min_eq_right e] using tail (m-b) s q T H (k i) ht e
  have h := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) => point i)
  simp only [Finset.sum_add_distrib,weighted_count,←Finset.sum_mul] at h
  simpa only [totalExcess,Nat.cast_sum] using h

end ProximityPrize.SubmissionBinaryLower.B6402OrderProfile

end Merged_OrderProfile
