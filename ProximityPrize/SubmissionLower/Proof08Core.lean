import ProximityPrize.SubmissionLower.Port79_28
import ProximityPrize.SubmissionLower.Port79_41
import ProximityPrize.SubmissionLower.Port79_42

/-!
# Delay certificates for the retained low factors of allocation 01

The general delay is the exact integer inverse of (6.1). Four additional
rows certify (6.2) on upward closed sets of shapes. All ranks refer to the
original row spaces or their images under exact polynomial division.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Koala6979.Proof08
noncomputable section

open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (shape4 B_A B_A_mono_right)
open Part28 (mass supportSize earlyLayer)

section Boxes

/- For d = x-y ≥ 0 the three slices count the enlarged box, with
the total cap reduced by each exponent of weight 1, 2 or 3. -/
def lineCount (d y:ℕ):ℕ:=
  ∑ a ∈ range (y+1),(d+(y-a)+1)

def planeCount (d y:ℕ):ℕ:=
  ∑ c ∈ range (y/2+1),lineCount (d+c) (y-2*c)

def solidCount (d y:ℕ):ℕ:=
  ∑ t ∈ range (y/3+1),planeCount (d+2*t) (y-3*t)

private theorem line_eq (d y:ℕ):2 * lineCount d y = (y+1)*(2*d+y+2):=by
  induction y with
  | zero => simp [lineCount] <;> ring
  | succ y ih =>
    have h:lineCount d (y+1) = lineCount d y + (d+(y+1)+1):=by
      unfold lineCount
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [h,mul_add,ih]
    ring

private theorem plane_le (d y:ℕ) :
    8 * planeCount d y ≤ (y+3)^2*(2*d+y+3):=by
  induction y using Nat.strong_induction_on generalizing d with
  | ind y ih =>
    by_cases h:y < 2
    · have e:planeCount d y = lineCount d y:=by
        simp [planeCount,show y/2 = 0 by omega]
      rw [e,show 8 * lineCount d y = 4 * (2 * lineCount d y) by ring,line_eq]
      interval_cases y <;> ring_nf <;> omega
    obtain ⟨r,rfl⟩: ∃ r,y = r+2:= ⟨y-2,by omega⟩
    have e:planeCount d (r+2) = planeCount (d+1) r + lineCount d (r+2):=by
      unfold planeCount
      rw [show (r+2)/2 = r/2+1 by omega,sum_range_succ']
      simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
      refine congrArg (fun n => n + lineCount d (r+2)) (sum_congr rfl ?_)
      intro i _
      rw [show d+(i+1) = d+1+i by omega,show r+2-2*(i+1) = r-2*i by omega]
    rw [e,mul_add,show 8 * lineCount d (r+2) = 4 * (2 * lineCount d (r+2)) by ring,
      line_eq]
    refine (Nat.add_le_add (ih r (by omega) (d+1)) le_rfl).trans ?_
    ring_nf
    omega

theorem solid_le (d y:ℕ) :
    864 * solidCount d y ≤ (y+6)^3*(24*d+13*y+30):=by
  induction y using Nat.strong_induction_on generalizing d with
  | ind y ih =>
    by_cases h:y < 3
    · have e:solidCount d y = planeCount d y:=by
        simp [solidCount,show y/3 = 0 by omega]
      rw [e,show 864 * planeCount d y = 108 * (8 * planeCount d y) by ring]
      refine (Nat.mul_le_mul_left 108 (plane_le d y)).trans ?_
      interval_cases y <;> ring_nf <;> omega
    obtain ⟨r,rfl⟩: ∃ r,y = r+3:= ⟨y-3,by omega⟩
    have e:solidCount d (r+3) = solidCount (d+2) r + planeCount d (r+3):=by
      unfold solidCount
      rw [show (r+3)/3 = r/3+1 by omega,sum_range_succ']
      simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
      refine congrArg (fun n => n + planeCount d (r+3)) (sum_congr rfl ?_)
      intro i _
      rw [show d+2*(i+1) = d+2+2*i by omega,show r+3-3*(i+1) = r-3*i by omega]
    rw [e,mul_add,show 864 * planeCount d (r+3) = 108 * (8 * planeCount d (r+3)) by ring]
    refine (Nat.add_le_add (ih r (by omega) (d+2))
      (Nat.mul_le_mul_left 108 (plane_le d (r+3)))).trans ?_
    ring_nf
    omega

private abbrev Slice:=Σ _:ℕ,Σ _:ℕ,ℕ

/-- Compare the actual triple sum of Part28 to a relaxed rectangle.
The last exponent ceiling can be dropped for all four exceptional rows. -/
theorem rect_le {x y z «X» «Y» :ℕ} (hx:x ≤ «X») (hy:y ≤ «Y») (hXY: «Y» ≤ «X») :
    864 * Part28.rectCount x y z + («Y»+6)^3 * (11*«Y») ≤ («Y»+6)^3 * (24*«X»+30):=by
  let d:= «X»-«Y»
  let A:Finset Slice:= (range («Y»/3+1)).sigma fun t =>
    (range ((«Y»-3*t)/2+1)).sigma fun c => range («Y»-3*t-2*c+1)
  let w:=fun e:Slice => d+2*e.1+e.2.1+(«Y»-3*e.1-2*e.2.1-e.2.2)+1
  have hw: (∑ e ∈ A,w e) = solidCount d «Y» :=by
    simp only [A,w,sum_sigma,solidCount,planeCount,lineCount]
  have hs:Part28.rectCount x y z ≤ solidCount d «Y» :=by
    calc
      _ ≤ ∑ q ∈ (Part28.triples y).filter (fun q => q.2.2 ≤ z),(«X»+1-Part28.len3 q):=by
        unfold Part28.rectCount
        exact sum_le_sum fun _ _ => Nat.sub_le_sub_right (by omega) _
      _ ≤ ∑ q ∈ Part28.triples «Y»,(«X»+1-Part28.len3 q):=by
        apply sum_le_sum_of_subset
        rintro ⟨a,c,t⟩ h
        exact Part28.mem_triples.mpr ((Part28.mem_triples.mp (mem_filter.mp h).1).trans hy)
      _ = ∑ e ∈ A,w e:=by
        refine sum_bij (fun q _ => (⟨q.2.2,⟨q.2.1,q.1⟩⟩:Slice)) ?_ ?_ ?_ ?_
        · rintro ⟨a,c,t⟩ h
          have:=Part28.mem_triples.mp h
          simp only [A,mem_sigma,mem_range]
          omega
        · rintro ⟨a,c,t⟩ _ ⟨a',c',t'⟩ _ eq
          have ha:a = a' :=congrArg (fun e:Slice => e.2.2) eq
          have hc:c = c' :=congrArg (fun e:Slice => e.2.1) eq
          have ht:t = t' :=congrArg (fun e:Slice => e.1) eq
          rw [ha,hc,ht]
        · rintro ⟨t,c,a⟩ h
          simp only [A,mem_sigma,mem_range] at h
          exact ⟨(a,c,t),Part28.mem_triples.mpr (by omega),rfl⟩
        · rintro ⟨a,c,t⟩ h
          have:=Part28.mem_triples.mp h
          change «X»+1-(a+c+t) = «X»-«Y»+2*t+c+(«Y»-3*t-2*c-a)+1
          omega
      _ = _:=hw
  refine (Nat.add_le_add_right ((Nat.mul_le_mul_left 864 hs).trans (solid_le d «Y»)) _).trans ?_
  rw [← mul_add,show 24*d+13*«Y»+30+11*«Y» = 24*«X»+30 by unfold d; omega]

private theorem simplex_le (x:ℕ):864 * (x+4).choose 4 ≤ 36 * (x+4)^4:=by
  have h (r:ℕ): (x+4).descFactorial r ≤ (x+4)^r:=by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih
  have hh:=h 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 4 = 24 by decide] at hh
  omega

/-- Costs for the intervals (total dominates, index dominates, simplex)
and the zero tail. The upper caps «X» and «Y» may relax the original shape. -/
structure Caps (b j:ℕ) (d:ℕ → ℕ):Prop where
  stop: ∀ i,32160 < i*b ∨ 13920 < i*j → d i = 0
  box: ∀ i «X» «Y»,32160-i*b ≤ «X» → 13920-i*j ≤ «Y» → «Y» ≤ «X» →
    864 * d i + («Y»+6)^3 * (11*«Y») ≤ («Y»+6)^3 * (24*«X»+30)
  last: ∀ i,864 * d i ≤ 36 * (32160-i*b+4)^4

theorem early_caps {b j b' j' :ℕ} (hb:b ≤ b') (hj:j ≤ j') :
    Caps b j (earlyLayer b' j'):=by
  constructor
  · intro i h
    have h₁:=Nat.mul_le_mul_left i hb
    have h₂:=Nat.mul_le_mul_left i hj
    unfold earlyLayer
    split <;> omega
  · intro i «X» «Y» hx hy hxy
    have h₁:=Nat.mul_le_mul_left i hb
    have h₂:=Nat.mul_le_mul_left i hj
    have hr:earlyLayer b' j' i ≤
        Part28.rectCount (32160-i*b') (13920-i*j') (4320-i*Part28.third b' j'):=by
      unfold earlyLayer
      split
      · exact Nat.zero_le _
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 864 hr) _).trans
      (rect_le (by omega) (by omega) hxy)
  · intro i
    have h₁:=Nat.mul_le_mul_left i hb
    have hs:earlyLayer b' j' i ≤ (32160-i*b'+4).choose 4:=by
      unfold earlyLayer
      split
      · exact Nat.zero_le _
      · exact (min_le_right _ _).trans (min_le_left _ _)
    exact ((Nat.mul_le_mul_left 864 hs).trans (simplex_le _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end Boxes

section Summation

/- All four moments are scaled by 60. Using n-2 in the fourth moment
keeps every coefficient nonnegative even at n = 0, 1. -/
def fourth (n:ℕ):ℕ:=
  2*(n-1)*n*(n-1+n)*(3*(n-2)*(n+1)+5)

theorem fourth_step (n:ℕ):fourth (n+1) = fourth n + 60*n^4:=by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    simp only [fourth,show n+2+1-1 = n+2 by omega,show n+2-1 = n+1 by omega,
      show n+2+1-2 = n+1 by omega,show n+2-2 = n by omega]
    ring

/-- Sixty times the sum of (a+h*i)^3 (c+t*i) for 0 ≤ i < n. -/
def polySum (a h c t n:ℕ):ℕ:=
  60*n*a^3*c + 30*n*(n-1)*(3*a^2*c*h+a^3*t) +
  10*n*(n-1)*(n-1+n)*(3*a*h^2*c+3*a^2*h*t) +
  15*(n*(n-1))^2*(c*h^3+3*a*h^2*t) + fourth n*t*h^3

private theorem polySum_step (a h c t n:ℕ) :
    polySum a h c t (n+1) = polySum a h c t n + 60*((a+h*n)^3*(c+t*n)):=by
  unfold polySum
  rw [fourth_step]
  cases n <;> simp only [Nat.succ_eq_add_one,Nat.zero_sub,Nat.add_sub_cancel] <;> ring

private theorem polySum_zero (a h c t:ℕ):polySum a h c t 0 = 0:=by
  simp [polySum,fourth]

theorem pref_step (d:ℕ → ℕ) (n:ℕ) :
    Part41.prefixMass d (n+1) = Part41.prefixMass d n + d (n+1):=by
  unfold Part41.prefixMass
  rw [sum_range_succ]

/-- Sum a bound backwards from the right endpoint, so the affine slopes
are natural numbers. The term with coefficient 11 remains on the left. -/
private theorem interval (d:ℕ → ℕ) (s n a h c t g w:ℕ)
    (H: ∀ k < n,864*d (s+n-k) + (a+h*k)^3*(g+w*k) ≤ (a+h*k)^3*(c+t*k)) :
    51840 * Part41.prefixMass d (s+n) + polySum a h g w n ≤
      51840 * Part41.prefixMass d s + polySum a h c t n:=by
  induction n generalizing s with
  | zero => simp only [Nat.add_zero,polySum_zero,le_refl]
  | succ n ih =>
    have h₁:=ih (s+1) (by
      intro k hk
      rw [show s+1+n = s+n.succ by omega]
      exact H k (by omega))
    have h₂:=H n (Nat.lt_succ_self n)
    rw [show s+n.succ-n = s+1 by omega] at h₂
    rw [pref_step d s] at h₁
    rw [show s+n.succ = s+1+n by omega,polySum_step,polySum_step]
    omega

private theorem slack {m h r k:ℕ} (h₁:r*h ≤ m) (h₂:k ≤ r) :
    m-(r-k)*h = m-r*h+h*k:=by
  have hk:=Nat.mul_le_mul_right h h₂
  rw [Nat.sub_mul,Nat.mul_comm h k]
  omega

def rectSum («X» b j s r:ℕ):ℕ:=
  let y:=13920-r*j
  let x:= «X»-r*b
  polySum (y+6) j (24*x+30) (24*b) (r-s) -
    polySum (y+6) j (11*y) (11*j) (r-s)

def simpleSum (b s r:ℕ):ℕ:=
  let x:=32160-r*b+4
  polySum x b (36*x) (36*b) (r-s)

theorem rect_segment {b j:ℕ} {d:ℕ → ℕ}
    (hd: ∀ i «X» «Y»,32160-i*b ≤ «X» → 13920-i*j ≤ «Y» → «Y» ≤ «X» →
      864 * d i + («Y»+6)^3 * (11*«Y») ≤ («Y»+6)^3 * (24*«X»+30))
    («X» u s r:ℕ) (hs:s ≤ r) (hx:r*u ≤ «X») (hy:r*j ≤ 13920)
    (h: ∀ i,s < i → i ≤ r → 32160-i*b ≤ «X»-i*u ∧ 13920-i*j ≤ «X»-i*u) :
    51840 * Part41.prefixMass d r ≤
      51840 * Part41.prefixMass d s + rectSum «X» u j s r:=by
  have eq:s+(r-s) = r:=by omega
  have hi:=interval d s (r-s) (13920-r*j+6) j (24*(«X»-r*u)+30) (24*u)
    (11*(13920-r*j)) (11*j) (by
      intro k hk
      rw [eq]
      obtain ⟨hb,hj⟩:=h (r-k) (by omega) (by omega)
      have he:=hd (r-k) («X»-(r-k)*u) (13920-(r-k)*j) hb le_rfl hj
      rw [slack hx (show k ≤ r by omega),slack hy (show k ≤ r by omega)] at he
      convert he using 1 <;> ring)
  rw [eq] at hi
  dsimp only [rectSum]
  omega

private theorem simple_segment {b j:ℕ} {d:ℕ → ℕ} (hd:Caps b j d)
    (s r:ℕ) (hs:s ≤ r) (hr:r*b ≤ 32160) :
    51840 * Part41.prefixMass d r ≤
      51840 * Part41.prefixMass d s + simpleSum b s r:=by
  have eq:s+(r-s) = r:=by omega
  have hi:=interval d s (r-s) (32160-r*b+4) b (36*(32160-r*b+4)) (36*b) 0 0 (by
    intro k hk
    rw [eq,zero_mul,zero_add,mul_zero,add_zero]
    have he:=hd.last (r-k)
    rw [slack hr (show k ≤ r by omega)] at he
    refine he.trans_eq ?_
    ring)
  rw [eq] at hi
  exact (Nat.le_add_right _ _).trans hi

private theorem stop_segment {b j:ℕ} {d:ℕ → ℕ} (hd:Caps b j d)
    (r:ℕ) (hr:32160 < (r+1)*b ∨ 13920 < (r+1)*j) (n:ℕ) :
    Part41.prefixMass d n ≤ Part41.prefixMass d r:=by
  induction n with
  | zero => simp [Part41.prefixMass]
  | succ n ih =>
    by_cases h:n+1 ≤ r
    · exact sum_le_sum_of_subset (range_mono h)
    have hb:=Nat.mul_le_mul_right b (show r+1 ≤ n+1 by omega)
    have hj:=Nat.mul_le_mul_right j (show r+1 ≤ n+1 by omega)
    rw [pref_step,hd.stop _ (by omega),add_zero]
    exact ih

/-- Each row is checked by just three polynomial evaluations (the first two
with their signed corrections) and constant endpoint comparisons. -/
def RowCheck (b j e p q r:ℕ):Prop:=
  p ≤ q ∧ q ≤ r ∧ r*b ≤ 32160 ∧ q*j ≤ 13920 ∧
  (32160 < (r+1)*b ∨ 13920 < (r+1)*j) ∧
  51840*((e-1)*supportSize) + rectSum 32160 b j 0 p +
    rectSum 13920 j j p q + simpleSum b q r < 51840*mass

theorem certify {b j e p q r:ℕ}
    (h:RowCheck b j e p q r)
    (h₁: ∀ i ≤ p,13920-i*j ≤ 32160-i*b)
    (h₂: ∀ i,p < i → i ≤ q → 32160-i*b ≤ 13920-i*j)
    {d:ℕ → ℕ} (hd:Caps b j d) (n:ℕ) :
    (e-1)*supportSize + Part41.prefixMass d n < mass:=by
  obtain ⟨hp,hq,hb,hj,hstop,hcost⟩:=h
  have a:=rect_segment (b:=b) (j:=j) (d:=d) hd.box 32160 b 0 p (Nat.zero_le _)
    ((Nat.mul_le_mul_right b (hp.trans hq)).trans hb)
    ((Nat.mul_le_mul_right j hp).trans hj) (fun i _ hi => ⟨le_rfl,h₁ i hi⟩)
  have b₁:=rect_segment (b:=b) (j:=j) (d:=d) hd.box 13920 j p q hp hj hj
    (fun i hi hi' => ⟨h₂ i hi hi',le_rfl⟩)
  have c:=simple_segment hd q r hq hb
  have z:=stop_segment hd r hstop n
  rw [show Part41.prefixMass d 0 = 0 by simp [Part41.prefixMass]] at a
  omega

theorem row30:RowCheck 30 6 12 760 843 1072:=by unfold RowCheck; decide
theorem row31:RowCheck 31 6 13 729 729 1037:=by unfold RowCheck; decide
theorem row19:RowCheck 19 9 12 1546 1546 1546:=by unfold RowCheck; decide
theorem row04:RowCheck 4 12 15 1160 1160 1160:=by unfold RowCheck; decide

/-- A small table of sufficient delays, extended by dominance in b and j. -/
def corner (b j:ℕ):ℕ:=
  if 4 ≤ b ∧ 12 ≤ j then 15 else
  if 31 ≤ b ∧ 6 ≤ j then 13 else
  if (30 ≤ b ∧ 6 ≤ j) ∨ (19 ≤ b ∧ 9 ≤ j) then 12 else 0

/-- The bound holds for every length, including a truncated family of layers. -/
theorem corner_le {b j n d:ℕ}
    (h:mass ≤ d * supportSize + Part41.prefixMass (earlyLayer b j) n) :
    corner b j ≤ d:=by
  have force (e:ℕ)
      (hh: (e-1)*supportSize + Part41.prefixMass (earlyLayer b j) n < mass):e ≤ d:=by
    by_contra hn
    exact hh.not_ge (h.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right supportSize (by omega:d ≤ e-1)) _))
  unfold corner
  split
  · rename_i h4
    exact force 15 (certify row04 (by intros; omega) (by intros; omega)
      (early_caps h4.1 h4.2) n)
  split
  · rename_i h31
    exact force 13 (certify row31 (by intros; omega) (by intros; omega)
      (early_caps h31.1 h31.2) n)
  split
  · rename_i hc
    rcases hc with h30 | h19
    · exact force 12 (certify row30 (by intros; omega) (by intros; omega)
        (early_caps h30.1 h30.2) n)
    · exact force 12 (certify row19 (by intros; omega) (by intros; omega)
        (early_caps h19.1 h19.2) n)
  · exact Nat.zero_le _

end Summation

section Inversion

/-- Integer part of the right side of (6.1). -/
def allowance:ℕ:=39380573231176024194

theorem allowance_iff (x:ℕ):10*131^3*x ≤ 81*101794^5 ↔ x ≤ allowance:=by
  unfold allowance
  norm_num
  omega

/-- Exact ceiling with the cutoff for factors outside the early product.
The floor in allowance is exact since the left side of (6.1) is integral. -/
def delay (n v:ℕ):ℕ:=
  max 11 ((n*mass + v*(mass-10*supportSize) - (allowance+1)) / (n*supportSize) + 1)

theorem delay_iff {n v k:ℕ} (hn:0 < n) :
    delay n v ≤ k ↔ 11 ≤ k ∧
      n*mass + v*(mass-10*supportSize) ≤ allowance + k*(n*supportSize):=by
  have hs:=Nat.mul_pos hn (show 0 < supportSize by decide)
  unfold delay
  rw [max_le_iff]
  apply and_congr_right
  intro hk
  change (n*mass + v*(mass-10*supportSize) - (allowance+1)) / (n*supportSize) < k ↔ _
  rw [Nat.div_lt_iff_lt_mul hs]
  have:=Nat.mul_pos (by omega:0 < k) hs
  omega

private theorem mass_split (n k:ℕ) :
    n*mass ≤ n*(mass-k*supportSize) + k*(n*supportSize):=by
  calc
    _ ≤ n*((mass-k*supportSize)+k*supportSize):=Nat.mul_le_mul_left n (by omega)
    _ = _:=by ring

/-- For a legal early weight, inversion agrees in both directions with the
truncated charge, even when k is so large that the charge on n vanishes. -/
theorem delay_exact {n v k:ℕ} (hn:0 < n) (hv:v ≤ 63) :
    delay n v ≤ k ↔ 11 ≤ k ∧ 10*131^3*
      (n*(mass-k*supportSize) + v*(mass-10*supportSize)) ≤ 81*101794^5:=by
  rw [delay_iff hn,allowance_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_cases hpos:k*supportSize ≤ mass
    · have he:n*(mass-k*supportSize) + k*(n*supportSize) = n*mass:=by
        rw [show k*(n*supportSize) = n*(k*supportSize) by ring,← mul_add,
          Nat.sub_add_cancel hpos]
      omega
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hpos),mul_zero,zero_add]
      exact (Nat.mul_le_mul_right _ hv).trans (by decide)
  · intro h
    exact (Nat.add_le_add_right (mass_split n k) _).trans (by
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_right h _)


/-- The inverse can be used directly with any Part28 list certificate,
including a sublist with early weight rounded down to 0 or 22. -/
theorem delay_of_budget {α:Type*} [DecidableEq α] {s:Finset α} {a:α}
    {ν e:α → ℕ} (ha:a ∉ s) (hb:Part28.DelayBudget (insert a s) ν e)
    (he: ∀ i ∈ s,e i ≤ 10) (hl:11 ≤ e a) (hn:0 < ν a)
    {v:ℕ} (hv:v ≤ ∑ i ∈ s,ν i) :
    delay (ν a) v ≤ e a:=by
  refine (delay_iff hn).mpr ⟨hl,?_⟩
  have h:ν a * (mass-e a*supportSize) + v*(mass-10*supportSize) ≤ allowance:=by
    rw [← allowance_iff]
    by_contra hbad
    have hh:=Part28.delay_test s a ha ν e hb he v (e a+1) hv
      (by rw [Nat.add_sub_cancel]; exact lt_of_not_ge hbad)
    omega
  exact (Nat.add_le_add_right (mass_split (ν a) (e a)) _).trans (by
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right h _)


/-- The full case uses v=0, the divided case v=22. The prefix case can
use its exact v and omit the corner term when computing its residual box. -/
def certifiedDelay (b j v:ℕ):ℕ:=max (delay (b+5*j) v) (corner b j)

theorem delay_table :
    certifiedDelay 30 6 0 = 12 ∧ certifiedDelay 31 6 0 = 13 ∧
    certifiedDelay 32 6 0 = 13 ∧ certifiedDelay 33 6 0 = 13 ∧
    certifiedDelay 34 6 0 = 13 ∧ certifiedDelay 19 9 0 = 12 ∧
    certifiedDelay 4 12 0 = 15:=by decide

end Inversion

section Payment

private def room (e x:ℕ):=101794 - (x-e)
private def reserve (e x:ℕ):=
  10*131^3*((e-x)*supportSize) + 81*(room e x)^5

/-- One step of (6.1). The first a units are paid at the support rate.
Only b units need the decreasing fourth-power estimate. -/
private theorem one_step {d e x v:ℕ} (hd:d ≤ supportSize)
    (hq:Part42.denom*d ≤ 81*(room e (x+v))^4) :
    10*131^3*(v*d) + reserve e (x+v) ≤ reserve e x:=by
  let a:= (e-x)-(e-(x+v))
  let b:=v-a
  have he:a+(e-(x+v)) = e-x:=by unfold a; omega
  have hv:a+b = v:=by unfold b a; omega
  have h₁:a*d + (e-(x+v))*supportSize ≤ (e-x)*supportSize:=by
    rw [← he,add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a hd) _
  let y:=room e (x+v)
  have h₂:5*b*y^4 + y^5 ≤ (room e x)^5:=by
    by_cases hz:y = 0
    · simp [hz]
    have hr:y+b = room e x:=by
      unfold y room at hz ⊢
      unfold b a
      omega
    rw [← hr]
    ring_nf
    omega
  have h₃:10*131^3*(b*d) + 81*y^5 ≤ 81*(room e x)^5:=by
    calc
      _ = 5*b*(Part42.denom*d) + 81*y^5:=by unfold Part42.denom; ring
      _ ≤ 5*b*(81*y^4) + 81*y^5:=Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
      _ = 81*(5*b*y^4 + y^5):=by ring
      _ ≤ _:=Nat.mul_le_mul_left _ h₂
  unfold reserve
  change 10*131^3*(v*d) + (10*131^3*((e-(x+v))*supportSize) + 81*y^5) ≤ _
  rw [show v*d = a*d+b*d by rw [← add_mul,hv],mul_add]
  omega

private theorem pay (d:ℕ → ℕ) (e v n:ℕ)
    (hs: ∀ i,d i ≤ supportSize)
    (hq: ∀ i,Part42.denom*d i ≤ 81*(room e (i*v))^4) :
    10*131^3*(v*Part41.prefixMass d n) + reserve e (n*v) ≤ reserve e 0:=by
  induction n with
  | zero => simp [Part41.prefixMass]
  | succ n ih =>
    have hh:=hq (n+1)
    rw [Nat.succ_mul n v] at hh
    have h:=one_step (hs _) hh
    rw [Nat.succ_mul n v,pref_step,mul_add v,mul_add (10*131^3)]
    omega

abbrev Jets (F:Type) [Field F]:=Part42.Jets F
abbrev Rows (F:Type) [Field F]:=ℕ → Submodule F (Jets F)
variable {F:Type} [Field F] {U:Rows F}

/-- The numerical data on the original contact filtration. -/
structure Source (U:Rows F):Prop where
  supply: ∃ n,mass ≤ Part41.prefixMass (fun i => Module.finrank F (U i)) n
  size: ∀ i,Module.finrank F (U i) ≤ supportSize
  box: ∀ i,∀ W ∈ U i,InBox (shape4 W) Part41.bank

/-- An upper bound on the true delay, defined by divisibility on whole layers. -/
def ByDelay (U:Rows F) (f:Jets F) (d:ℕ):Prop:=
  ∀ i,∀ W ∈ U i,f^(i-d) ∣ W

theorem ByDelay.mono {f:Jets F} {a b:ℕ} (ha:ByDelay U f a) (hab:a ≤ b) :
    ByDelay U f b:=
  fun i _ hw => (pow_dvd_pow f (Nat.sub_le_sub_left hab i)).trans (ha i _ hw)

theorem ByDelay.of_span {f:Jets F} {d:ℕ} {G:ℕ → Set (Jets F)}
    (hU: ∀ i,U i = Submodule.span F (G i))
    (h: ∀ i,∀ W ∈ G i,f^(i-d) ∣ W):ByDelay U f d:=by
  intro i W hw
  let I:Ideal (Jets F):=Ideal.span {f^(i-d)}
  have hsub:U i ≤ I.restrictScalars F:=by
    rw [hU]
    exact Submodule.span_le.mpr fun g hg => Ideal.mem_span_singleton.mpr (h i g hg)
  exact Ideal.mem_span_singleton.mp (hsub hw)

private theorem weight_mul {f g:Jets F} (hf:f ≠ 0) (hg:g ≠ 0) :
    Part42.weight (f*g) = Part42.weight f + Part42.weight g:=by
  unfold Part42.weight
  rw [Part42.caps_mul hf hg]
  simp only [K1_13.Shape.plus]
  ring

private theorem weight_pow {f:Jets F} (hf:f ≠ 0) (k:ℕ) :
    Part42.weight (f^k) = Part42.weight f * k:=by
  unfold Part42.weight
  rw [Part42.caps_pow hf]
  simp only [K1_13.Shape.scale]
  ring

variable {α:Type*}

private theorem price_product (s:Finset α) (f:α → Jets F) (k:α → ℕ)
    (hn: ∀ a ∈ s,f a ≠ 0) :
    Part42.weight (∏ a ∈ s,f a ^ k a) = ∑ a ∈ s,Part42.weight (f a)*k a:=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,← MvPolynomial.C_1]
    simp only [Part42.weight,Part42.caps,totalDegree_C,weightedTotalDegree_C,
      mul_zero,add_zero]
  | @insert a s ha ih =>
    have hs: ∀ i ∈ s,f i ≠ 0:=fun i hi => hn i (mem_insert_of_mem hi)
    have h₁:=hn a (mem_insert_self _ _)
    have h₂: (∏ i ∈ s,f i ^ k i) ≠ 0:=
      prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hs i hi)
    rw [prod_insert ha,sum_insert ha,weight_mul (pow_ne_zero _ h₁) h₂,
      weight_pow h₁,ih hs]

private theorem layer_cost (hu:Source U) (s:Finset α) (f:α → Jets F) (d:α → ℕ)
    (hn: ∀ a ∈ s,f a ≠ 0)
    (hc: ∀ a ∈ s,∀ b ∈ s,a ≠ b → IsRelPrime (f a) (f b))
    (hd: ∀ a ∈ s,ByDelay U (f a) (d a)) (i:ℕ) :
    Part42.denom * Module.finrank F (U i) ≤
      81*(room (∑ a ∈ s,Part42.weight (f a)*d a) (i * ∑ a ∈ s,Part42.weight (f a)))^4:=by
  let Q:= ∏ a ∈ s,f a ^ (i-d a)
  have hQ:Q ≠ 0:=prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (hn a ha)
  have div: ∀ W ∈ U i,Q ∣ W:=by
    intro W hW
    apply Finset.prod_dvd_of_isRelPrime
    · intro a ha b hb hne
      exact (hc a ha b hb hne).pow
    · exact fun a ha => hd a ha i W hW
  have h:i*(∑ a ∈ s,Part42.weight (f a)) ≤
      (∑ a ∈ s,Part42.weight (f a)*d a) + Part42.weight Q:=by
    unfold Q
    rw [price_product s f (fun a => i-d a) hn,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [mul_comm i,← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (Part42.divided_rank (U i) (hu.box i) hQ div).trans ?_
  unfold room
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.sub_le_sub_left (by omega) 101794) 4)

/-- The full Part28 budget, with arbitrary indices and no assumption
that all factors have positive charge. The early product can itself be
one of the factors, with the remaining factor coprime to it. -/
theorem delay_budget (hu:Source U) (s:Finset α) (f:α → Jets F) (d:α → ℕ)
    (hn: ∀ a ∈ s,f a ≠ 0)
    (hc: ∀ a ∈ s,∀ b ∈ s,a ≠ b → IsRelPrime (f a) (f b))
    (hd: ∀ a ∈ s,ByDelay U (f a) (d a)) :
    Part28.DelayBudget s (fun a => Part42.weight (f a)) d:=by
  let t:=s.filter fun a => d a * supportSize ≤ mass
  have ht:t ⊆ s:=filter_subset _ _
  let v:= ∑ a ∈ t,Part42.weight (f a)
  let e:= ∑ a ∈ t,Part42.weight (f a)*d a
  obtain ⟨n,hn₁⟩:=hu.supply
  have hp:=pay (fun i => Module.finrank F (U i)) e v n hu.size
    (layer_cost hu t f d (fun a ha => hn a (ht ha))
      (fun a ha b hb => hc a (ht ha) b (ht hb)) (fun a ha => hd a (ht ha)))
  have hm:10*131^3*(v*mass) ≤ reserve e 0:=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v hn₁)).trans
      ((Nat.le_add_right _ _).trans hp)
  have he: (∑ a ∈ s,Part42.weight (f a)*(mass-d a*supportSize)) + e*supportSize =
      v*mass:=by
    have hsub: (∑ a ∈ t,Part42.weight (f a)*(mass-d a*supportSize)) =
        ∑ a ∈ s,Part42.weight (f a)*(mass-d a*supportSize):=by
      apply sum_subset ht
      intro a ha hat
      have hgt: ¬ d a*supportSize ≤ mass:=fun h => hat (mem_filter.mpr ⟨ha,h⟩)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hgt),mul_zero]
    unfold e v
    rw [← hsub,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [mul_assoc,← mul_add,Nat.sub_add_cancel (mem_filter.mp ha).2]
  rw [← he,Nat.mul_add] at hm
  simp only [reserve,room,Nat.zero_sub,Nat.sub_zero] at hm
  rw [Nat.add_comm] at hm
  exact Nat.le_of_add_le_add_left hm




end Payment

section Individual

variable {F:Type} [Field F] {U:Rows F} {f:Jets F}

private theorem term_fits {g:Jets F} {m:Part28.Exp4} (hm:m ∈ g.support) :
    Part28.Fits (shape4 g).b (shape4 g).j (shape4 g).t m:=by
  have hb:m.sum (fun _ k => k) ≤ g.totalDegree:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at hb
  have hj:Finsupp.weight (fun i:Fin 4 => i.val) m ≤ (shape4 g).j:=
    Finset.le_sup (f:=fun v => Finsupp.weight (fun i:Fin 4 => i.val) v) hm
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),
    Fin.sum_univ_four] at hj
  simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two] at hj
  refine ⟨hb,by omega,?_⟩
  change m 3 ≤ g.degreeOf 3
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f:=fun v:Part28.Exp4 => v 3) hm

theorem third_le (ht:0 < (shape4 f).t) :
    Part28.third (shape4 f).b (shape4 f).j ≤ (shape4 f).t:=by
  have h: (shape4 f).j ≤ 2*(shape4 f).b + (shape4 f).t:=by
    change f.support.sup (fun m => Finsupp.weight (fun i:Fin 4 => i.val) m) ≤ _
    refine Finset.sup_le fun m hm => ?_
    have h₁:= (term_fits hm).1
    have h₂:= (term_fits hm).2.2
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four]
    simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
    omega
  unfold Part28.third
  omega

/-- Honest quotient space of a layer in which every row is divisible. -/
def quotient (U:Rows F) (f:Jets F) (d i:ℕ):=
  (U (d+i)).comap (LinearMap.mulLeft F (f^i))

theorem quotient_rank {d:ℕ} (hf:f ≠ 0) (hd:ByDelay U f d) (i:ℕ) :
    Module.finrank F (quotient U f d i) = Module.finrank F (U (d+i)):=by
  let L:=LinearMap.mulLeft F (f^i)
  let M:quotient U f d i →ₗ[F] U (d+i):=
    (L.domRestrict (quotient U f d i)).codRestrict (U (d+i)) (fun q => q.property)
  have hinj:Function.Injective M:=by
    intro g h eq
    have hm:f^i*g.val = f^i*h.val:=congrArg Subtype.val eq
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero i hf) hm)
  have hsur:Function.Surjective M:=by
    rintro ⟨g,hg⟩
    have h:=hd (d+i) g hg
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨q,hq⟩:=h
    exact ⟨⟨q,by change f^i*q ∈ U (d+i); rwa [← hq]⟩,Subtype.ext hq.symm⟩
  exact (LinearEquiv.ofBijective M ⟨hinj,hsur⟩).finrank_eq

theorem quotient_residual (hu:Source U) (hf:f ≠ 0) (ht:0 < (shape4 f).t)
    {d i:ℕ} {g:Jets F} (hg:g ∈ quotient U f d i)
    {m:Part28.Exp4} (hm:m ∈ g.support) :
    Part28.Residual (shape4 f).b (shape4 f).j i m:=by
  have hn:=MvPolynomial.support_nonempty.mp ⟨m,hm⟩
  have h:InBox (Part42.caps (f^i*g)) Part41.bank:=hu.box (d+i) (f^i*g) hg
  rw [Part42.caps_mul (pow_ne_zero _ hf) hn,Part42.caps_pow hf] at h
  change InBox (((shape4 f).scale i).plus (shape4 g)) Part41.bank at h
  have h₁:=Nat.mul_le_mul_left i (third_le ht)
  have h₂:=term_fits hm
  simp only [InBox,K1_13.Shape.plus,K1_13.Shape.scale,Part41.bank] at h
  unfold Part28.Fits at h₂
  unfold Part28.Residual
  omega

/-- Rank comparison before selecting any surviving prime. -/
theorem individual_rank (hu:Source U) (hf:f ≠ 0) (ht:0 < (shape4 f).t)
    {d:ℕ} (hd:ByDelay U f d) (i:ℕ) :
    Module.finrank F (U (d+i)) ≤ earlyLayer (shape4 f).b (shape4 f).j i:=by
  let V:=quotient U f d i
  let b:= (shape4 f).b
  let j:= (shape4 f).j
  have hterm: ∀ g ∈ V,∀ m ∈ g.support,Part28.Residual b j i m:=
    fun _ hg _ hm => quotient_residual hu hf ht hg hm
  have hr:Module.finrank F V = Module.finrank F (U (d+i)):=quotient_rank hf hd i
  change Module.finrank F (U (d+i)) ≤ earlyLayer b j i
  rw [← hr]
  unfold earlyLayer
  split
  · rename_i hex
    have hz:V = ⊥ :=by
      apply eq_bot_iff.mpr
      intro g hg
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr hn
      have hh:=hterm g hg m hm
      unfold Part28.Residual at hh
      omega
    rw [hz]; simp
  · refine le_min (hr.le.trans (hu.size _)) (le_min ?_ ?_)
    · apply Part28.simplex_dim
      intro g hg m hm
      have:= (hterm g hg m hm).1
      omega
    · obtain ⟨C,hC,hcard⟩:=
        Part28.rect_cover (32160-i*b) (13920-i*j) (4320-i*Part28.third b j)
      have sub:V ≤ MvPolynomial.restrictSupport F (C:Set Part28.Exp4):=by
        intro g hg
        rw [MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        apply hC
        have hh:=hterm g hg m hm
        unfold Part28.Residual at hh
        unfold Part28.Fits
        omega
      have _:Module.Finite F (MvPolynomial.restrictSupport F (C:Set Part28.Exp4)):=
        MvPolynomial.restrictSupport_finite C.finite_toSet
      have h:=Submodule.finrank_mono sub
      rw [MvPolynomial.finrank_restrictSupport_finset] at h
      exact h.trans hcard

/-- Generalized (6.2) at d, with an explicit finite length inherited
from the supply. The first d layers use only the support-size bound. -/
theorem individual_test (hu:Source U) (hf:f ≠ 0) (ht:0 < (shape4 f).t)
    {d:ℕ} (hd:ByDelay U f d) :
    ∃ n,mass ≤ d*supportSize + Part41.prefixMass
      (earlyLayer (shape4 f).b (shape4 f).j) n:=by
  obtain ⟨n,hn⟩:=hu.supply
  let a:=fun i => Module.finrank F (U (i+1))
  have hs: (∑ i ∈ range n,a i) ≤ ∑ i ∈ range (d+n),a i:=
    sum_le_sum_of_subset (range_mono (by omega))
  rw [sum_range_add] at hs
  refine ⟨n,hn.trans (hs.trans (Nat.add_le_add ?_ ?_))⟩
  · calc
      _ ≤ ∑ _i ∈ range d,supportSize:=sum_le_sum fun i _ => hu.size (i+1)
      _ = _:=by simp
  · refine sum_le_sum fun i _ => ?_
    dsimp only [a]
    rw [Nat.add_assoc]
    exact individual_rank hu hf ht hd (i+1)

theorem corner_of_rows (hu:Source U) (hf:f ≠ 0) (ht:0 < (shape4 f).t)
    {d:ℕ} (hd:ByDelay U f d) :
    corner (shape4 f).b (shape4 f).j ≤ d:=by
  obtain ⟨n,hn⟩:=individual_test hu hf ht hd
  exact corner_le hn

end Individual

section Early

variable {F:Type} [Field F] {U:Rows F} {f E:Jets F}

/-- All the factors that must disappear before retention, up to associates. -/
def Complete (U:Rows F) (E:Jets F):Prop:=
  ∀ f:Jets F,Irreducible f → 0 < (shape4 f).t → ByDelay U f 10 → f ∣ E

structure EarlySet (U:Rows F) (s:Finset (Jets F)):Prop where
  irr: ∀ f ∈ s,Irreducible f
  top: ∀ f ∈ s,0 < (shape4 f).t
  rel: ∀ f ∈ s,∀ g ∈ s,f ≠ g → IsRelPrime f g
  early: ∀ f ∈ s,ByDelay U f 10

theorem EarlySet.product {s:Finset (Jets F)} (hs:EarlySet U s) :
    ByDelay U (∏ g ∈ s,g) 10:=by
  intro i W hW
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · exact fun f hf g hg hne => (hs.rel f hf g hg hne).pow
  · exact fun f hf => hs.early f hf i W hW

theorem EarlySet.weight {s:Finset (Jets F)} (hs:EarlySet U s) (hu:Source U) :
    (∑ f ∈ s,Part42.weight f) ≤ 63:=
  Part28.early_weight s Part42.weight (fun _ => 10)
    (delay_budget hu s id (fun _ => 10) (fun f hf => (hs.irr f hf).ne_zero)
      hs.rel hs.early) (fun _ _ => le_rfl)

theorem EarlySet.weight_eq {s:Finset (Jets F)} (hs:EarlySet U s) :
    Part42.weight (∏ g ∈ s,g) = ∑ g ∈ s,Part42.weight g:=by
  simpa only [id_eq,pow_one,mul_one] using
    price_product s id (fun _ => 1) (fun f hf => (hs.irr f hf).ne_zero)

theorem positive_weight (ht:0 < (shape4 f).t):0 < Part42.weight f:=by
  have hj:3*(shape4 f).t ≤ (shape4 f).j:=Part42.top_le_index f
  change 0 < (shape4 f).b + 5*(shape4 f).j
  omega

/-- No enumeration of the prime factors of a deep generator is needed.
Maximize the integral weight, which is at most 63 by the budget. -/
theorem early_product_exists (hu:Source U) :
    ∃ s:Finset (Jets F),EarlySet U s ∧ Complete U (∏ g ∈ s,g):=by
  classical
  let A:= (range 64).filter fun n =>
    ∃ s:Finset (Jets F),EarlySet U s ∧ (∑ g ∈ s,Part42.weight g) = n
  have mem {s:Finset (Jets F)} (hs:EarlySet U s) :
      (∑ g ∈ s,Part42.weight g) ∈ A:=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs.weight hu)),s,hs,rfl⟩
  have empty:EarlySet U ∅ :=
    ⟨by simp,by simp,by simp,by simp⟩
  obtain ⟨n,hn,hmax⟩:=A.exists_max_image id ⟨_,mem empty⟩
  obtain ⟨s,hs,heq⟩:= (mem_filter.mp hn).2
  refine ⟨s,hs,?_⟩
  intro f hi ht hd
  by_contra hnprod
  have hnew:f ∉ s:=fun hf => hnprod (dvd_prod_of_mem id hf)
  have hrel (g:Jets F) (hg:g ∈ s):IsRelPrime f g:=
    hi.isRelPrime_iff_not_dvd.mpr (fun h => hnprod (h.trans (dvd_prod_of_mem id hg)))
  have hw:EarlySet U (insert f s):=by
    constructor
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg'
      · exact hi
      · exact hs.irr g hg'
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg'
      · exact ht
      · exact hs.top g hg'
    · intro g hg h hh hne
      rcases mem_insert.mp hg with rfl | hg'
      · rcases mem_insert.mp hh with rfl | hh'
        · exact (hne rfl).elim
        · exact hrel _ hh'
      · rcases mem_insert.mp hh with rfl | hh'
        · exact (hrel _ hg').symm
        · exact hs.rel _ hg' _ hh' hne
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg'
      · exact hd
      · exact hs.early g hg'
  have hle: (∑ g ∈ insert f s,Part42.weight g) ≤ n:=hmax _ (mem hw)
  rw [sum_insert hnew,heq] at hle
  have:=positive_weight ht
  omega

/-- A single early divisor also satisfies the sharp weight limit. -/
theorem early_weight (hu:Source U) (hE:E ≠ 0) (he:ByDelay U E 10) :
    Part42.weight E ≤ 63:=by
  have h:=delay_budget hu ({()}:Finset Unit) (fun _ => E) (fun _ => 10)
    (fun _ _ => hE) (by simp) (fun _ _ => he)
  simpa using Part28.early_weight {()} (fun _ => Part42.weight E) (fun _ => 10)
    h (fun _ _ => le_rfl)

/-- Two slots suffice for the candidate and the entire early product.
The latter is not required to be irreducible. -/
theorem base_of_rows (hu:Source U) (hf:f ≠ 0) (hn:0 < Part42.weight f)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hrel:IsRelPrime f E)
    {d v:ℕ} (hd:ByDelay U f d) (hl:11 ≤ d) (hv:v ≤ Part42.weight E) :
    delay (Part42.weight f) v ≤ d:=by
  let g:Bool → Jets F:=fun t => if t then f else E
  let a:Bool → ℕ:=fun t => if t then d else 10
  have h:=delay_budget hu (insert true {false}) g a
    (by intro t _; cases t; exact hE; exact hf)
    (by
      intro t _ u _ hne
      cases t <;> cases u
      · exact (hne rfl).elim
      · exact hrel.symm
      · exact hrel
      · exact (hne rfl).elim)
    (by intro t _; cases t; exact he; exact hd)
  exact delay_of_budget (s:= {false}) (a:=true) (ν:=fun t => Part42.weight (g t))
    (e:=a) (by simp) h (by simp [a]) hl hn (v:=v) (by simpa [g] using hv)

/-- Universal delay test at a retained factor. In particular this answers
the comparison to any actual delay defined by minimality on generators. -/
theorem retained_delay (hu:Source U) (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hcomp:Complete U E) (hmiss: ¬ f ∣ E)
    {d v:ℕ} (hd:ByDelay U f d) (hv:v ≤ Part42.weight E) :
    certifiedDelay (shape4 f).b (shape4 f).j v ≤ d:=by
  have hl:11 ≤ d:=by
    by_contra hn
    exact hmiss (hcomp f hi ht (hd.mono (by omega)))
  exact max_le (base_of_rows hu hi.ne_zero (positive_weight ht) hE he
    (hi.isRelPrime_iff_not_dvd.mpr hmiss) hd hl hv) (corner_of_rows hu hi.ne_zero ht hd)

/-- All three choices of early mass in §9. The prefix uses the unmodified
integer inverse, so its residual slot agrees exactly with the prefix price. -/
theorem three_modes (hu:Source U) (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hcomp:Complete U E) (hmiss: ¬ f ∣ E)
    {d:ℕ} (hd:ByDelay U f d) :
    certifiedDelay (shape4 f).b (shape4 f).j 0 ≤ d ∧
    (InBox ⟨2,4,1⟩ (shape4 E) → certifiedDelay (shape4 f).b (shape4 f).j 22 ≤ d) ∧
    delay (Part42.weight f) (Part42.weight E) ≤ d:=by
  have h:=fun v (hv:v ≤ Part42.weight E) => retained_delay hu hi ht hE he hcomp hmiss hd hv
  refine ⟨h 0 (Nat.zero_le _),?_,(le_max_left _ _).trans (h _ le_rfl)⟩
  intro hb
  apply h 22
  change 22 ≤ (shape4 E).b + 5*(shape4 E).j
  simp only [InBox] at hb
  omega

end Early

section Witnesses

variable {F:Type} [Field F] {U:Rows F} {E f:Jets F} {v e:ℕ}

private theorem first_failure {W:Jets F} {n:ℕ} (h: ¬ f^n ∣ W) :
    ∃ a < n,f^a ∣ W ∧ ¬ f^(a+1) ∣ W:=by
  induction n with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ n ih =>
    by_cases ha:f^n ∣ W
    · exact ⟨n,Nat.lt_succ_self n,ha,h⟩
    obtain ⟨a,hl,hd,hn⟩:=ih ha
    exact ⟨a,Nat.lt_succ_of_lt hl,hd,hn⟩

/-- Failure of the preceding divisibility bound occurs already at an
original generator. This preserves any physical weight bound on generators. -/
theorem attaining_generator (hu:Source U) {G:ℕ → Set (Jets F)}
    (span: ∀ i,U i = Submodule.span F (G i))
    (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hc:Complete U E) (hm: ¬ f ∣ E)
    (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v) :
    ∃ l,∃ W ∈ G l,∃ a,a+e ≤ l ∧ f^a ∣ W ∧ ¬ f^(a+1) ∣ W ∧ E^(e-10) ∣ W:=by
  have hn: ¬ ByDelay U f (e-1):=by
    intro hd
    have:=hup.trans (retained_delay hu hi ht hE he hc hm hd hv)
    omega
  have hfail: ∃ l,∃ W ∈ G l,¬ f^(l-(e-1)) ∣ W:=by
    by_contra h
    apply hn
    exact ByDelay.of_span span fun i W hW => by
      by_contra hbad
      exact h ⟨i,W,hW,hbad⟩
  obtain ⟨l,W,hW,hfailW⟩:=hfail
  obtain ⟨a,ha,hd,hnd⟩:=first_failure hfailW
  have hw:W ∈ U l:=by
    rw [span l]
    exact Submodule.subset_span hW
  exact ⟨l,W,hW,a,by omega,hd,hnd,
    (pow_dvd_pow E (by omega:e-10 ≤ l-10)).trans (he l W hw)⟩

theorem attaining (hu:Source U) (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hc:Complete U E) (hm: ¬ f ∣ E)
    (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v) :
    ∃ l,∃ W ∈ U l,∃ a,a+e ≤ l ∧ f^a ∣ W ∧ ¬ f^(a+1) ∣ W ∧ E^(e-10) ∣ W:=by
  exact attaining_generator hu (G:=fun i => (U i:Set (Jets F)))
    (fun i => by simp) hi ht hE he hc hm hv hlo hup

/-- The prefix residual slot is genuine even at the largest certified delay.
In particular no negative cap has been hidden by truncated subtraction. -/
theorem residual_nonnegative (hu:Source U) (hi:Irreducible f) (ht:0 < (shape4 f).t)
    (hE:E ≠ 0) (he:ByDelay U E 10) (hc:Complete U E) (hm: ¬ f ∣ E)
    (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v) :
    (e-10)*(shape4 E).b ≤ 32160 ∧ (e-10)*(shape4 E).j ≤ 13920 ∧
      (e-10)*(shape4 E).t ≤ 4320:=by
  obtain ⟨l,W,hW,a,_,_,hn,g,hg⟩:=attaining hu hi ht hE he hc hm hv hlo hup
  have hgn:g ≠ 0:=by
    intro hz
    apply hn
    rw [hg,hz,mul_zero]
    exact dvd_zero _
  have hbox:InBox (Part42.caps W) Part41.bank:=hu.box l W hW
  rw [hg,Part42.caps_mul (pow_ne_zero _ hE) hgn,Part42.caps_pow hE] at hbox
  change InBox (((shape4 E).scale (e-10)).plus (shape4 g)) Part41.bank at hbox
  simp only [InBox,Part41.bank,K1_13.Shape.scale,K1_13.Shape.plus] at hbox
  omega

variable {ι:Type*} {D:Part41.Surfaces F ι}

/-- The early product is fixed before the incidence assignment. -/
structure Retained (U:Rows F) (E:Jets F) (D:Part41.Surfaces F ι):Prop where
  source:Source U
  ne:E ≠ 0
  early:ByDelay U E 10
  complete:Complete U E
  avoids: ∀ i ∈ D.T,E ∉ D.P i
  orders: ∀ l,∀ W ∈ U l,Part41.OnAll D (l-3) W

theorem Retained.misses (R:Retained U E D) {i:ι} (hi:i ∈ D.T)
    (hf:f ∈ D.P i): ¬ f ∣ E:=
  fun h => R.avoids i hi ((D.P i).mem_of_dvd h hf)

/-- The witness in exactly the form used by the positive-top disjunct
of Part41.DirectInput. No incidence gives the first disjunct for free. -/
theorem Retained.direct (R:Retained U E D)
    (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v)
    {u cost:ℕ}
    (hcost:u * B_A (Part41.chart (shape4 f)) (Part41.ch (shape4 f))
      (Part41.clip (Part41.residual (shape4 E) (e-10))) ≤ (e-3)*cost) :
    Part41.DirectInput D u f cost:=by
  by_cases h: ∀ i ∈ D.T,f ∉ D.P i
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hiT,hf⟩:=h
  have hm:=R.misses hiT hf
  obtain ⟨l,W,hW,a,hl,hd,hn,hdiv⟩:=
    attaining R.source hi ht R.ne R.early R.complete hm hv hlo hup
  exact Or.inr (Or.inr ⟨hi,ht,hp,W,E,a,e,l,hlo,hl,R.source.box l W hW,
    R.orders l W hW,hd,hn,hi.isRelPrime_iff_not_dvd.mpr hm,R.avoids,hdiv,hcost⟩)

variable [CharP F K1.p]

/-- The same certificate constructs a proper companion independently of
any mixed-volume inequality. -/
theorem Retained.companion (R:Retained U E D)
    (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    (hm: ¬ f ∣ E) (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v) :
    ∃ Q:Jets F,Q ≠ 0 ∧ IsRelPrime f Q ∧
      InBox (shape4 Q) (Part41.residual (shape4 E) (e-10)) ∧ Part41.OnAll D (e-3) Q:=by
  obtain ⟨l,W,hW,a,hl,hd,hn,hdiv⟩:=
    attaining R.source hi ht R.ne R.early R.complete hm hv hlo hup
  exact Part41.derivative_companion D hi ht hp (R.source.box l W hW)
    (Part41.onAll_mono D (R.orders l W hW) (by omega:e-3+a ≤ l-3))
    hd hn (hi.isRelPrime_iff_not_dvd.mpr hm) R.avoids hdiv

/-- Pad the chart *before* applying the mixed estimate. Thus one can
use the upper endpoint of the last-degree interval in all three methods,
without presuming that the price is monotone in the chart. -/
theorem Retained.padded_price (R:Retained U E D) (mix:Part41.MixedPairs D)
    (hi:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    (hv:v ≤ Part42.weight E) (hlo:10 < e)
    (hup:e ≤ certifiedDelay (shape4 f).b (shape4 f).j v)
    {s q:Shape} (hs:InBox (shape4 f) s) (hq:InBox q (shape4 E)) :
    1920 * (e-3) * Part41.mass D D.T f ≤
      B_A (Part41.chart s) (Part41.ch s) (Part41.clip (Part41.residual q (e-10))):=by
  by_cases hout: ∀ i ∈ D.T,f ∉ D.P i
  · have hz:Part41.mass D D.T f = 0:=by
      apply Finset.sum_eq_zero
      intro i hiT
      rw [D.outside i hiT f (hout i hiT),zero_mul]
    rw [hz,mul_zero]
    exact Nat.zero_le _
  push Not at hout
  obtain ⟨i,hiT,hf⟩:=hout
  obtain ⟨Q,hn,hr,hbox,hord⟩:=R.companion hi ht hp (R.misses hiT hf) hv hlo hup
  have hsub:Part41.through D f ⊆ D.T:=fun _ hx => ((Part41.mem_through D).mp hx).1
  have hc:Part41.CommonChart D (Part41.through D f) (Part41.chart s):=by
    exact ⟨le_max_right _ _,ht.trans_le hs.2.2,le_max_right _ _,f,hi,ht,hp,
      ⟨hs.1.trans (le_max_left _ _),hs.2.1.trans (le_max_left _ _),hs.2.2⟩,
      fun _ hx => ((Part41.mem_through D).mp hx).2⟩
  have hbox' :InBox (shape4 Q) (Part41.residual q (e-10)):=by
    exact ⟨hbox.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hq.1) _),
      hbox.2.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hq.2.1) _),
      hbox.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hq.2.2) _)⟩
  rw [← Part41.mass_through D f]
  refine (Part41.price_of_companion D mix hsub hc hi.ne_zero hn hr hbox'
    (r:=e-3) (fun j hj => hord j (hsub hj))).trans ?_
  refine Koala6978.Jet4.Subcase2bCore.B_A_mono_left hc.1 hc.2.1 hc.2.2.1 ?_ ?_
  · unfold Part41.clip
    refine ⟨le_max_right _ _,?_⟩
    dsimp only
    have h:=min_le_right (Part41.residual q (e-10)).t ((Part41.residual q (e-10)).j / 3)
    omega
  · exact ⟨max_le_max hs.1 hs.2.1,hs.2.1,hs.2.2⟩

end Witnesses

end


end Koala6979.Proof08
