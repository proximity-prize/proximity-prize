import ProximityPrize.SubmissionLower.Z6970ExpandedRemainderRuns
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 3000000

namespace ExpandedTaper6970.RemFast
open Wide50EulerPrimary (denN dd cumP cumI)

def denNf (u : ℕ) : ℕ :=
  (fun q r => Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2))
    (Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))))
    (Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q (Nat.sub q 1)) 2)))
    (Nat.mul (Nat.mul (Nat.mul 6 q) (Nat.sub q 1)) (Nat.sub q 2))) (Nat.div u 6) (Nat.mod u 6)

theorem denNf_eq (u : ℕ) : denNf u = denN u := rfl

def ddf (a b : ℕ) : ℕ := cond (Nat.ble b a) (denNf (Nat.sub a b)) 0
theorem ddf_eq (a b : ℕ) : ddf a b = dd a b := by
  unfold ddf dd
  cases hb : Nat.ble b a with
  | true => rw [if_pos (Nat.le_of_ble_eq_true hb)]; exact denNf_eq _
  | false =>
    rw [if_neg (fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb)]; rfl


def cpN (d u : ℕ) : ℕ :=
  (fun v => Nat.add (Nat.add (Nat.add (denNf v) (ddf v (Nat.add (Nat.mul 2 d) 3)))
    (ddf v (Nat.add (Nat.mul 2 d) 4))) (ddf v (Nat.add (Nat.mul 2 d) 5)))
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d))

def cnN (d u : ℕ) : ℕ :=
  (fun v => Nat.add (Nat.add (Nat.add (ddf v (Nat.add d 1)) (ddf v (Nat.add d 2)))
    (ddf v (Nat.add d 3))) (ddf v (Nat.add (Nat.mul 3 d) 6)))
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d))

theorem vsel_eq (d u : ℕ) :
    (cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)) = min u (3*d) := by
  have h3 : Nat.mul 3 d = 3*d := rfl
  rw [h3, Nat.min_def]
  by_cases h : u ≤ 3*d
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble u (3*d) = false := by
      cases hb : Nat.ble u (3*d) with
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
      | false => rfl
    rw [if_neg h, hb]; rfl

theorem cpN_eq (d u : ℕ) : cpN d u = denN (min u (3*d)) + dd (min u (3*d)) (2*d+3) +
    dd (min u (3*d)) (2*d+4) + dd (min u (3*d)) (2*d+5) := by
  unfold cpN
  rw [vsel_eq]
  simp only [ddf_eq, denNf_eq]
  rfl

theorem cnN_eq (d u : ℕ) : cnN d u = dd (min u (3*d)) (d+1) + dd (min u (3*d)) (d+2) +
    dd (min u (3*d)) (d+3) + dd (min u (3*d)) (3*d+6) := by
  unfold cnN
  rw [vsel_eq]
  simp only [ddf_eq]
  rfl

theorem cumP_eq (d u : ℕ) : cumP d u = (cpN d u : ℤ) - (cnN d u : ℤ) := by
  rw [cpN_eq, cnN_eq]
  unfold cumP
  rfl

def cpZ : ℤ → ℤ → ℕ
  | Int.ofNat d, Int.ofNat u => cpN d u
  | _, _ => 0
def cnZ : ℤ → ℤ → ℕ
  | Int.ofNat d, Int.ofNat u => cnN d u
  | _, _ => 0

theorem cumI_eq (d u : ℤ) : cumI d u = (cpZ d u : ℤ) - (cnZ d u : ℤ) := by
  cases d with
  | ofNat d =>
    cases u with
    | ofNat u => simp [cumI, cpZ, cnZ, cumP_eq]
    | negSucc u => simp [cumI, cpZ, cnZ]
  | negSucc d => simp [cumI, cpZ, cnZ]


open Wide50EulerPrimary (oldCountI kernelLowerI targetCountI cappedCountI)
open K1_13_2 (Flag)

abbrev SP := ℕ × ℕ
def spv (x : SP) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)
def spAdd (x y : SP) : SP := (Nat.add x.1 y.1, Nat.add x.2 y.2)
def spNeg (x : SP) : SP := (x.2, x.1)
def spSub (x y : SP) : SP := spAdd x (spNeg y)
theorem spv_add (x y : SP) : spv (spAdd x y) = spv x + spv y := by
  simp only [spv, spAdd, Nat.add_eq]; push_cast; ring
theorem spv_neg (x : SP) : spv (spNeg x) = - spv x := by
  simp only [spv, spNeg]; ring
theorem spv_sub (x y : SP) : spv (spSub x y) = spv x - spv y := by
  simp only [spSub, spv_add, spv_neg]; ring

def cumPN (d u : ℤ) : SP := (cpZ d u, cnZ d u)
theorem spv_cumPN (d u : ℤ) : spv (cumPN d u) = cumI d u := by
  rw [cumI_eq]; rfl

def cappedPN (d u cap : ℤ) : SP :=
  if cap < 0 then (0,0) else spSub (cumPN d u) (cumPN (d - cap - 1) (u - 3 * (cap + 1)))
theorem spv_cappedPN (d u cap : ℤ) : spv (cappedPN d u cap) = cappedCountI d u cap := by
  unfold cappedPN cappedCountI
  split
  · rfl
  · rw [spv_sub, spv_cumPN, spv_cumPN]

def oldPN (F : Flag) : SP :=
  spSub (cappedPN F.degree F.upper F.cap) (cappedPN F.degree (min F.upper (F.lower - 1)) F.cap)
theorem spv_oldPN (F : Flag) : spv (oldPN F) = oldCountI F := by
  unfold oldPN oldCountI
  rw [spv_sub, spv_cappedPN, spv_cappedPN]

def targetPN (F : Flag) : SP :=
  if F.order - 1 - F.lower + F.degree < 0 then (0,0) else
    spAdd (spSub (spSub (cumPN F.degree (F.order - 1))
      (cumPN (F.degree - (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1))
        (F.order - 1 - 3 * (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1))))
      (cumPN F.degree (F.lower - 1)))
      (cumPN (F.degree - (min F.degree ((F.order - 1 - F.lower + F.degree) / 4) + 1)) (F.lower - 1))
theorem spv_targetPN (F : Flag) : spv (targetPN F) = targetCountI F := by
  unfold targetPN targetCountI
  dsimp only
  split
  · rfl
  · simp only [spv_add, spv_sub, spv_cumPN]

def kernelPN (F : Flag) : SP :=
  if F.degree < 0 || F.upper < 0 || F.cap < 0 then (0,0) else spSub (oldPN F) (targetPN F)
theorem spv_kernelPN (F : Flag) : spv (kernelPN F) = kernelLowerI F := by
  unfold kernelPN kernelLowerI
  split
  · rfl
  · rw [spv_sub, spv_oldPN, spv_targetPN]

def altPN (q a : ℕ) : SP :=
  spSub (oldPN (rowFlag q a)) (kernelPN {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a})

def altF (q a : ℕ) : ℕ := Nat.sub (altPN q a).1 (altPN q a).2

theorem altF_eq (q a : ℕ) : altF q a = alternateFee q a := by
  have h : spv (altPN q a) = oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a} := by
    unfold altPN
    rw [spv_sub, spv_oldPN, spv_kernelPN]
  have e : alternateFee q a = (oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a}).toNat := rfl
  rw [e]
  unfold altF
  unfold spv at h
  simp only [Nat.sub_eq]
  generalize altPN q a = p at *
  generalize (oldCountI (rowFlag q a) -
      kernelLowerI {rowFlag q a with degree := (rowFlag q a).degree - valuePower q a}) = xv at *
  omega

def sumAltF (q lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sumAltF q lo n) (altF q (Nat.add lo n))

theorem sumAltF_eq (q lo n : ℕ) : sumAltF q lo n = TaperBudget.sumRange (fun j => alternateFee q (lo+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumAltF, TaperBudget.sumRange, ih, altF_eq, Nat.add_eq]


open TaperMoments (denPrefix basePrefix cumPrefix)
open K1_13_2 (cumulative)
open Wide50EulerPrimary (cumulative_eq)


def f2 (q : ℕ) : ℕ := Nat.mul q (Nat.sub q 1)
def f3 (q : ℕ) : ℕ := Nat.mul (Nat.mul q (Nat.sub q 1)) (Nat.sub q 2)
def f4 (q : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.mul q (Nat.sub q 1)) (Nat.sub q 2)) (Nat.sub q 3)

theorem cast_f2 (q : ℕ) : (f2 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) := by
  rcases q with _ | q
  · rfl
  · simp [f2]
theorem cast_f3 (q : ℕ) : (f3 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) * ((q:ℤ) - 2) := by
  rcases q with _ | _ | q
  · rfl
  · rfl
  · have e1 : q+1+1-1 = q+1 := by omega
    have e2 : q+1+1-2 = q := by omega
    simp only [f3, Nat.mul_eq, Nat.sub_eq, e1, e2]
    push_cast; ring
theorem cast_f4 (q : ℕ) : (f4 q : ℤ) = (q:ℤ) * ((q:ℤ) - 1) * ((q:ℤ) - 2) * ((q:ℤ) - 3) := by
  rcases q with _ | _ | _ | q
  · rfl
  · rfl
  · rfl
  · have e1 : q+1+1+1-1 = q+1+1 := by omega
    have e2 : q+1+1+1-2 = q+1 := by omega
    have e3 : q+1+1+1-3 = q := by omega
    simp only [f4, Nat.mul_eq, Nat.sub_eq, e1, e2, e3]
    push_cast; ring

def denPrefixN (m : ℕ) : ℕ :=
  (fun q r =>
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul 984 q) (Nat.mul 3084 (f2 q))) (Nat.mul 1728 (f3 q))) (Nat.mul 216 (f4 q)))
      (Nat.mul 24 r)) (Nat.mul 4 (Nat.mul (f2 r) (Nat.add r 1))))
      (Nat.mul 12 (Nat.mul q (Nat.add (Nat.mul 44 r) (Nat.mul 7 (f2 r))))))
      (Nat.mul 4 (Nat.mul q (f3 r))))
      (Nat.mul 12 (Nat.mul (f2 q) (Nat.add (Nat.mul 57 r) (Nat.mul 3 (f2 r))))))
      (Nat.mul 144 (Nat.mul r (f3 q)))) (Nat.div m 6) (Nat.mod m 6)

theorem denPrefixN_eq (m : ℕ) : denPrefix (m : ℤ) = (denPrefixN m : ℤ) := by
  unfold denPrefix
  rw [if_neg (by omega)]
  have hq : (m : ℤ) / 6 = ((m / 6 : ℕ) : ℤ) := by omega
  have hr : (m : ℤ) % 6 = ((m % 6 : ℕ) : ℤ) := by omega
  have h1 : Nat.div m 6 = m / 6 := rfl
  have h2 : Nat.mod m 6 = m % 6 := rfl
  simp only [hq, hr, denPrefixN, Nat.add_eq, Nat.mul_eq, h1, h2]
  push_cast [cast_f2, cast_f3, cast_f4]
  ring


def dpf (u c : ℕ) : ℕ := cond (Nat.ble c u) (denPrefixN (Nat.sub u c)) 0

theorem dp_dpf (u c : ℕ) : denPrefix ((u:ℤ) - (c:ℤ)) = (dpf u c : ℤ) := by
  unfold dpf
  cases hb : Nat.ble c u with
  | true =>
    have h := Nat.le_of_ble_eq_true hb
    have e : (u:ℤ) - (c:ℤ) = ((u - c : ℕ) : ℤ) := by omega
    rw [e, denPrefixN_eq]; rfl
  | false =>
    have h : ¬ c ≤ u := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
    unfold denPrefix
    rw [if_pos (by omega)]; rfl

def baseP (d u : ℕ) : SP :=
  (Nat.add (Nat.add (Nat.add (dpf u 0) (dpf u (Nat.add (Nat.mul 2 d) 3)))
      (dpf u (Nat.add (Nat.mul 2 d) 4))) (dpf u (Nat.add (Nat.mul 2 d) 5)),
   Nat.add (Nat.add (Nat.add (dpf u (Nat.add d 1)) (dpf u (Nat.add d 2)))
      (dpf u (Nat.add d 3))) (dpf u (Nat.add (Nat.mul 3 d) 6)))

theorem basePrefix_eq (d u : ℕ) : basePrefix d u = spv (baseP d u) := by
  have h0 := dp_dpf u 0
  have h1 := dp_dpf u (d+1)
  have h2 := dp_dpf u (d+2)
  have h3 := dp_dpf u (d+3)
  have h4 := dp_dpf u (2*d+3)
  have h5 := dp_dpf u (2*d+4)
  have h6 := dp_dpf u (2*d+5)
  have h7 := dp_dpf u (3*d+6)
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  unfold basePrefix spv baseP
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [sub_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring


def spScale (k : ℕ) (x : SP) : SP := (Nat.mul k x.1, Nat.mul k x.2)
theorem spv_scale (k : ℕ) (x : SP) : spv (spScale k x) = (k : ℤ) * spv x := by
  simp only [spv, spScale, Nat.mul_eq]; push_cast; ring

def cumPrefixPN (d n : ℕ) : SP :=
  (fun u => spAdd (baseP d u)
    (spScale (Nat.mul 24 (Nat.sub n u)) (cpN d (Nat.mul 3 d), cnN d (Nat.mul 3 d))))
    (cond (Nat.ble n (Nat.add (Nat.mul 3 d) 1)) n (Nat.add (Nat.mul 3 d) 1))

theorem usel_eq (d n : ℕ) :
    (cond (Nat.ble n (Nat.add (Nat.mul 3 d) 1)) n (Nat.add (Nat.mul 3 d) 1)) = min n (3*d+1) := by
  have h3 : Nat.add (Nat.mul 3 d) 1 = 3*d+1 := rfl
  rw [h3, Nat.min_def]
  by_cases h : n ≤ 3*d+1
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble n (3*d+1) = false := by
      cases hb : Nat.ble n (3*d+1) with
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
      | false => rfl
    rw [if_neg h, hb]; rfl

theorem cumulative_3d (d : ℕ) : cumulative (d : ℤ) (3 * (d : ℤ)) = (cpN d (3*d) : ℤ) - (cnN d (3*d) : ℤ) := by
  rw [cumulative_eq, ← cumP_eq]
  unfold cumI
  rw [if_neg (by simp)]
  have e1 : (d : ℤ).toNat = d := by omega
  have e2 : (3 * (d : ℤ)).toNat = 3 * d := by omega
  rw [e1, e2]

theorem cumPrefixPN_eq (d n : ℕ) : cumPrefix d n = spv (cumPrefixPN d n) := by
  unfold cumPrefixPN
  rw [usel_eq]
  unfold cumPrefix
  dsimp only
  rw [basePrefix_eq, cumulative_3d, spv_add, spv_scale]
  unfold spv
  simp only [Nat.mul_eq, Nat.sub_eq]
  push_cast
  ring

def cumLeadPN (d u : ℤ) : SP := if d < 0 then (0,0) else cumPrefixPN d.toNat u.toNat
theorem cumLeadPN_eq (d u : ℤ) : cumLead d u = spv (cumLeadPN d u) := by
  unfold cumLead cumLeadPN
  split
  · rfl
  · exact cumPrefixPN_eq _ _

def cappedPrefixPN (d u : ℤ) : SP := spSub (cumLeadPN d u) (cumLeadPN (d-501) (u-1503))
theorem cappedPrefixPN_eq (d u : ℤ) : cappedPrefix d u = spv (cappedPrefixPN d u) := by
  unfold cappedPrefix cappedPrefixPN
  rw [spv_sub, ← cumLeadPN_eq, ← cumLeadPN_eq]

def cappedWindowPN (d u : ℤ) (n : ℕ) : SP :=
  spSub (cappedPrefixPN d (u+1)) (cappedPrefixPN d (u+1-n))
theorem cappedWindowPN_eq (d u : ℤ) (n : ℕ) : cappedWindow d u n = spv (cappedWindowPN d u n) := by
  unfold cappedWindow cappedWindowPN
  rw [spv_sub, ← cappedPrefixPN_eq, ← cappedPrefixPN_eq]

def targetWindowPN (d u : ℤ) (n : ℕ) : SP :=
  spSub (cumLeadPN d (u+1)) (cumLeadPN d (u+1-n))
theorem targetWindowPN_eq (d u : ℤ) (n : ℕ) : targetWindow d u n = spv (targetWindowPN d u n) := by
  unfold targetWindow targetWindowPN
  rw [spv_sub, ← cumLeadPN_eq, ← cumLeadPN_eq]

def activeRunPN (q lo n : ℕ) : SP :=
  (fun d : ℤ =>
    spSub (if lo < 3000 then spScale (Nat.mul 24 n) (cappedPN d 1679 500)
      else cappedWindowPN d (4678-(lo : ℤ)) n) (cappedWindowPN d (1678-(lo : ℤ)) n))
    ((min q (cap q) : ℕ) : ℤ)

theorem activeRunPN_eq (q lo n : ℕ) : activeRun q lo n = spv (activeRunPN q lo n) := by
  unfold activeRun activeRunPN
  dsimp only
  rw [spv_sub, ← cappedWindowPN_eq]
  congr 1
  split
  · rw [spv_scale, spv_cappedPN]; simp only [Nat.mul_eq]; push_cast; ring
  · exact cappedWindowPN_eq _ _ _

def targetRunPN (q lo n : ℕ) : SP :=
  (fun d : ℤ => if 2999-(q : ℤ)+d < 0 then (0,0) else
    (fun rem : ℤ => (fun u v : ℤ =>
      spAdd (spSub (spSub (targetWindowPN d u n) (targetWindowPN (d-rem) (u-3*rem) n))
        (targetWindowPN d v n)) (targetWindowPN (d-rem) v n))
      (4678-(q : ℤ)-(lo : ℤ)) (1678-(lo : ℤ)))
      (min d ((2999-(q : ℤ)+d)/4)+1))
    ((min q (cap q) : ℕ) : ℤ)

theorem targetRunPN_eq (q lo n : ℕ) : targetRun q lo n = spv (targetRunPN q lo n) := by
  unfold targetRun targetRunPN
  dsimp only
  split
  · rfl
  · simp only [spv_add, spv_sub, targetWindowPN_eq]


def selectRunPN (q lo n m : ℕ) : SP :=
  if m = 0 then activeRunPN q lo n else
  if m = 2 then targetRunPN q lo n else
  (Nat.mul 24 (sumAltF q lo n), 0)

theorem selectRunPN_eq (q lo n m : ℕ) : selectRun q lo n m = spv (selectRunPN q lo n m) := by
  unfold selectRun selectRunPN
  split
  · exact activeRunPN_eq _ _ _
  · split
    · exact targetRunPN_eq _ _ _
    · rw [← sumAltF_eq]; simp only [spv, Nat.mul_eq]; push_cast; ring

def replayPN : ℕ → ℕ → List Run → SP
  | _,_,[] => (0,0)
  | q,lo,(n,m)::tail => spAdd (selectRunPN q lo n m) (replayPN q (Nat.add lo n) tail)

theorem replayPN_eq (q lo : ℕ) (runs : List Run) : replay q lo runs = spv (replayPN q lo runs) := by
  induction runs generalizing lo with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨n, m⟩ := e
    simp only [replay, replayPN, spv_add, selectRunPN_eq, ih, Nat.add_eq]

def verifyBatchF : ℕ → List RunRow → Bool
  | _,[] => true
  | q,(bill,runs)::tail =>
      ((decide (span runs = 4679-q) && valid 0 runs) &&
        Nat.ble (replayPN q 0 runs).1 (Nat.add (replayPN q 0 runs).2 (Nat.mul 24 bill))) &&
        verifyBatchF (Nat.add q 1) tail

theorem verifyBatchF_sound (lo : ℕ) (data : List RunRow) (h : verifyBatchF lo data = true) :
    verifyBatch lo data = true := by
  induction data generalizing lo with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨bill, runs⟩ := e
    simp only [verifyBatchF, Bool.and_eq_true, decide_eq_true_eq, Nat.add_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h5 := Nat.le_of_ble_eq_true h3
    simp only [verifyBatch, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ih _ h4⟩
    rw [replayPN_eq]
    unfold spv
    simp only [Nat.mul_eq] at h5
    omega

end ExpandedTaper6970.RemFast
