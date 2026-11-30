import ProximityPrize.SubmissionBinaryLower.Native6407Caps
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
open B6401ContactKerD
open B6401Params hiding A
open B6407HybridP64 (A)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A convex cofactor dimension majorant retaining the individual parity blocks.
The global weight bounds the range of even ordinate indices. -/
def upper (w cap s : ℕ) (z : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤s then ∑ b ∈ Finset.range (cap/(2*w)+1),
      max 0 ((z-((k*(w-1)+r*w+2*b*w : ℕ):ℚ))/2+1)
    else 0

theorem upper_sound (w cap W s : ℕ) (z : ℚ) (hw : 0<w)
    (hc : W≤cap) (hz : (W:ℚ)≤z) : (varsKerDExact w W s:ℚ)≤upper w cap s z := by
  unfold varsKerDExact upper
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with span
  · set c := k*(w-1)+r*w
    by_cases h : c≤W
    · simp only [h, ↓reduceIte]
      rw [←sum_parity_block_eq w (W-c) hw,Nat.cast_sum]
      have extend : Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1) :=
        Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
      refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
        intro i _ _
        exact le_max_left _ _))
      intro b hb
      have hb' : b≤(W-c)/(2*w) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hbw : 2*b*w≤W-c := by
        rw [show 2*b*w=b*(2*w) by ring]
        exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
      have div := Nat.div_mul_le_self (W-c-2*b*w) 2
      have dq : (((W-c-2*b*w)/2 : ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ) := by exact_mod_cast div
      rw [Nat.cast_sub hbw,Nat.cast_sub h] at dq
      push_cast at dq
      apply le_max_of_le_right
      push_cast
      linarith only [dq,hz]
    · simp only [h, ↓reduceIte,Nat.cast_zero]
      exact Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  · simp

private theorem hinge_convex (c x y t : ℚ) (h0 : 0≤t) (h1 : t≤1) :
    max 0 ((((1-t)*x+t*y)-c)/2+1) ≤
      (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1) := by
  have nh : 0≤1-t := by linarith
  apply max_le
  · positivity
  · have hx := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
    have hy := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
    nlinarith only [hx,hy]

theorem upper_convex (w cap s : ℕ) (x y t : ℚ) (h0 : 0≤t) (h1 : t≤1) :
    upper w cap s ((1-t)*x+t*y) ≤ (1-t)*upper w cap s x+t*upper w cap s y := by
  unfold upper
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro r _
  split_ifs
  · simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => hinge_convex _ x y t h0 h1)
  · simp

def upperNum (w cap s : ℕ) (z den : ℤ) : ℤ :=
  4*w*den*(∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤s then ∑ b ∈ Finset.range (cap/(2*w)+1),
      max 0 (z-((k*(w-1)+r*w+2*b*w : ℕ):ℤ)*den+2*den)
    else 0)

theorem upperNum_eq (w cap s : ℕ) (z den : ℤ) (hw : 0<w) (hd : 0<den) :
    (upperNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ) = upper w cap s ((z:ℚ)/den) := by
  have hq : (0:ℚ)<den := by exact_mod_cast hd
  have qw : (0:ℚ)<w := by exact_mod_cast hw
  unfold upperNum upper
  push_cast
  rw [show ∀ a : ℚ, 4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
    intro a
    field_simp [hq.ne',qw.ne']
    <;> ring]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  split_ifs
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [←max_div_div_right (by positivity : (0:ℚ)≤2*(den:ℚ)),zero_div]
    congr 1
    field_simp [hq.ne']
    <;> ring
  · simp

def upperSafe (w cap s : ℕ) (z : ℚ) := max 1 (upper w cap s z)

def upperSafeNum (w cap s : ℕ) (z den : ℤ) :=
  max (8*(w:ℤ)*den*den) (upperNum w cap s z den)

theorem upperSafe_convex (w cap s : ℕ) (x y t : ℚ) (h0 : 0≤t) (h1 : t≤1) :
    upperSafe w cap s ((1-t)*x+t*y) ≤ (1-t)*upperSafe w cap s x+t*upperSafe w cap s y := by
  unfold upperSafe
  have hn := sub_nonneg.mpr h1
  apply max_le
  · have a := mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) hn
    have b := mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
    nlinarith only [a,b]
  · have a := mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) hn
    have b := mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
    linarith only [upper_convex w cap s x y t h0 h1,a,b]

theorem upperSafeNum_eq (w cap s : ℕ) (z den : ℤ) (hw : 0<w) (hd : 0<den) :
    (upperSafeNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ) = upperSafe w cap s ((z:ℚ)/den) := by
  have pos : 0<((8*(w:ℤ)*den*den:ℤ):ℚ) := by positivity
  unfold upperSafeNum upperSafe
  rw [Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',upperNum_eq w cap s z den hw hd]

def enabled (d m s : ℕ) : Bool := decide (d=2 ∧ m=8 ∧ s=6)

def vquotLbQ (d m s : ℕ) (c : ℚ) : ℚ :=
  if enabled d m s then
    let W := 2*A*m-1
    ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
  else B6407FarkasVerifier.vquotLbQ d m s c

def vquotNum (d m s : ℕ) (cNum cDen : ℤ) : ℤ :=
  if enabled d m s then
    let W := 2*A*m-1
    (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
      upperSafeNum wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
  else B6407IntFarkas.vquotNum d m s cNum cDen

theorem vquotLbQ_ge_secant (d m s : ℕ) (hm : 0<m) {lo hi c : ℚ}
    (hlo : lo≤c) (hhi : c≤hi) (hlt : lo<hi) :
    let t := (c-lo)/(hi-lo)
    (1-t)*vquotLbQ d m s lo+t*vquotLbQ d m s hi ≤ vquotLbQ d m s c := by
  intro t
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    let D : ℚ := (N:ℚ)*m*m
    have npos : (0:ℚ)<N := by decide
    have mpos : (0:ℚ)<m := by exact_mod_cast hm
    have dpos : 0<D := by dsimp [D]; positivity
    have hden : 0<hi-lo := sub_pos.mpr hlt
    have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have ht1 : t≤1 := (div_le_one hden).mpr (sub_le_sub_right hhi lo)
    have hx : c=(1-t)*lo+t*hi := by dsimp [t]; field_simp [hden.ne']; ring
    have hW : ((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY) := by
      rw [hx]
      ring
    have hconv := upperSafe_convex wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
    rw [←hW] at hconv
    change (1-t)*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
      t*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
    rw [show ∀ v l r : ℚ, (1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
      fun _ _ _ => by ring]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
  · exact B6407FarkasVerifier.vquotLbQ_ge_secant d m s hm hlo hhi hlt

theorem vquotLbQ_le_exact (d m s WF : ℕ) (hm : 0<m) (hW : WF≤2*A*m-1)
    {c : ℚ} (hc : c*wY≤WF) :
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2*A*m-1) s-varsKerDExact wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
        ((N:ℚ)*m*m) := by
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    have sub_le : ((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY := by rw [Nat.cast_sub hW]; linarith only [hc]
    have hup := upper_sound wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
    have exact_cast : (varsKerDExact wY W s:ℚ)-(varsKerDExact wY (W-WF) (s-d):ℚ) ≤
        ((varsKerDExact wY W s-varsKerDExact wY (W-WF) (s-d):ℕ):ℚ) := by
      by_cases h : varsKerDExact wY (W-WF) (s-d)≤varsKerDExact wY W s
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
        exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
    exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
  · exact B6407FarkasVerifier.vquotLbQ_le_exact d m s WF hm hW hc

theorem vquotNum_div_eq (d m s : ℕ) (hm : 0<m) (cNum cDen : ℤ) (hDen : 0<cDen) :
    (vquotNum d m s cNum cDen:ℚ)/(B6407IntFarkas.vquotDen m cDen:ℚ)=
      vquotLbQ d m s ((cNum:ℚ)/cDen) := by
  unfold vquotNum vquotLbQ
  split_ifs
  · unfold B6407IntFarkas.vquotDen
    dsimp only
    let W := 2*A*m-1
    have den : (0:ℚ)<cDen := by exact_mod_cast hDen
    have wm : (0:ℚ)<wY := by decide
    have nm : (0:ℚ)<N := by decide
    have mm : (0:ℚ)<m := by exact_mod_cast hm
    have hz : (W:ℚ)-(cNum:ℚ)/cDen*wY =
        ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen := by
      push_cast
      field_simp [den.ne']
    change _=((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(cNum:ℚ)/cDen*wY))/_
    rw [hz,←upperSafeNum_eq wY W (s-d) _ cDen (by decide) hDen]
    push_cast
    field_simp [den.ne',wm.ne',nm.ne',mm.ne']
    ring
  · exact B6407IntFarkas.vquotNum_div_eq d m s hm cNum cDen hDen


end ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
