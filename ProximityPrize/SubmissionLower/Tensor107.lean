import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.BevelBill
import ProximityPrize.SubmissionLower.Parity
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Contact Banner Tests Bevel Contact.Triple Contact.Triple.LineEight
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H F G : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}
  {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {a b c d e f g h i j l m n p q r s t u v w : ℕ} {x y : Shape} {α β : k}
local notation "jets" => fieldJet E ρ fam
local notation "pd" => MvPolynomial.pderiv

/- Step14 reserve by repeated partial derivatives.
    
The local coordinates of the tube give the four operators
t ∂₀ + ∂₁, t² ∂₀ − 2 ∂₂, t³ ∂₀ + 6 ∂₃, t⁴ ∂₀.
Here t denotes lineX. A cell records the three exponents of the
positive-index derivatives. Order l determines the exponent of ∂₀. -/
namespace Tens

abbrev Cell := ℕ × ℕ × ℕ
def mass (A : Cell) := A.1+A.2.1+A.2.2
def wt (A : Cell) := A.1+2*A.2.1+3*A.2.2
def grade (l : ℕ) (A : Cell) := wt A + 4*(l-mass A)
def mix (A B : Cell) := A.1.choose B.1 * A.2.1.choose B.2.1 * A.2.2.choose B.2.2

def rect (A : Cell) := Finset.range (A.1+1) ×ˢ (Finset.range (A.2.1+1) ×ˢ Finset.range (A.2.2+1))
theorem in_rect {A B : Cell} :
    B ∈ rect A ↔ B.1 ≤ A.1 ∧ B.2.1 ≤ A.2.1 ∧ B.2.2 ≤ A.2.2 := by
  simp [rect,Nat.lt_succ_iff]

def idx (l : ℕ) (A : Cell) : Shape :=
  Finsupp.single 0 (l-mass A) + Finsupp.single 1 A.1 +
    Finsupp.single 2 A.2.1 + Finsupp.single 3 A.2.2
@[simp] theorem idx0 (l : ℕ) (A : Cell) : idx l A 0 = l-mass A := by simp [idx]
@[simp] theorem idx1 (l : ℕ) (A : Cell) : idx l A 1 = A.1 := by simp [idx]
@[simp] theorem idx2 (l : ℕ) (A : Cell) : idx l A 2 = A.2.1 := by simp [idx]
@[simp] theorem idx3 (l : ℕ) (A : Cell) : idx l A 3 = A.2.2 := by simp [idx]
theorem idx_deg (l : ℕ) (A : Cell) (ha : mass A ≤ l) : (idx l A).degree = l := by
  simp only [deg_eq,idx0,idx1,idx2,idx3]
  unfold mass at *
  omega

def sliceD (l : ℕ) (A : Cell) (H : Form k) := cut (idx l A) H

theorem slice_eq (l : ℕ) (A : Cell) (H : Form k) :
    sliceD l A H = iter 0 (l-mass A) (iter 1 A.1 (iter 2 A.2.1 (iter 3 A.2.2 H))) := by
  simp only [sliceD,cut,idx0,idx1,idx2,idx3]

theorem slice_mem {A : Cell} (hx : x ∈ (sliceD l A H).support) :
    x+idx l A ∈ H.support := by
  rw [slice_eq] at hx
  have he := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hx)))
  simpa only [idx,add_assoc] using he

theorem inactive {A : Cell} (hu : Raw.index H ≤ u) (ht : Clipped.endWeight H ≤ h)
    (he : ¬ (wt A ≤ u ∧ A.2.2 ≤ h)) : sliceD l A H = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hz := slice_mem hx
  have hi := (Finset.le_sup (f:=fun x : Shape => ord x) hz).trans hu
  have hd := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hz).trans ht
  rw [Clipped.tag_eq] at hd
  rw [ord_eq] at hi
  simp only [Finsupp.add_apply,idx1,idx2,idx3] at hd hi
  unfold wt at he
  omega

theorem iter_const (i : Coord) (n : ℕ) (a : Form k) (ha : pd i a=0) (H : Form k) :
    iter i n (a*H) = a*iter i n H := by
  induction n with
  | zero => simp only [iter_zero]
  | succ n ih => rw [iter_more,ih,pderiv_mul,ha,zero_mul,zero_add,iter_more]

theorem iter_move (i j : Coord) (n m : ℕ) (F : Form k) :
    iter i n (iter j m F) = iter j m (iter i n F) := by
  induction m with
  | zero => simp only [iter_zero]
  | succ m ih => rw [iter_more,iter_pd,ih,iter_more j m]

theorem iter_join (i : Coord) (n m : ℕ) (F : Form k) :
    iter i n (iter i m F) = iter i (n+m) F := by
  rw [iter,iter,iter,Function.iterate_add_apply]

theorem iter_sum {ι : Type} (i : Coord) (n : ℕ) (T : Finset ι) (G : ι → Form k) :
    iter i n (∑ e ∈ T, G e) = ∑ e ∈ T, iter i n (G e) := by
  induction n with
  | zero => simp only [iter_zero]
  | succ n ih => simp only [iter_more,ih,map_sum]

theorem pd_nat (i : Coord) (n : ℕ) : pd i (n : Form k)=0 := by
  rw [←map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k)),pderiv_C]

theorem split_sum (n : ℕ) (G : ℕ → Form k) :
    ∑ i ∈ range (n+1+1), ((n+1).choose i : Form k) * G i =
    ∑ i ∈ range (n+1), (n.choose i : Form k) * (G i + G (i+1)) := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [sum_range_succ (f:=fun i => (n.choose (i+1) : Form k) * G (i+1)),sum_range_succ' (f:=fun i => (n.choose i : Form k) * G i)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.cast_zero,zero_mul,add_zero]
  abel

/- Binomial expansion of l derivatives of the tube. A row A has first
three multiplicities A and fourth multiplicity l − mass A. For each
column B the only power of t is grade l A − wt B. -/
theorem apart (i j : Coord) (w : ℕ) (a : Form k) (ha : pd i a=0)
    (hr : ∀ F : Form k, pd i (tube α β F) =
      lineX α^w * tube α β (pd 0 F) + a*tube α β (pd j F)) (n : ℕ) (H : Form k) :
    iter i n (tube α β H) =
    ∑ r ∈ range (n+1), (n.choose r : Form k) *
      (lineX α^(w*(n-r)) * a^r * tube α β (iter 0 (n-r) (iter j r H))) := by
  induction n generalizing H with
  | zero => simp
  | succ n ih =>
    rw [iter_next,hr,iter_plus,iter_const _ _ _ (lp i w),iter_const _ _ _ ha,
      ih,ih,mul_sum,mul_sum,←sum_add_distrib,split_sum]
    refine sum_congr rfl fun r hr' => ?_
    have hl : r≤n := Nat.le_of_lt_succ (mem_range.mp hr')
    rw [show n+1-r = n-r+1 by omega,Nat.succ_sub_succ_eq_sub,mul_add w,mul_one,pow_add,
      iter_next 0,←iter_pd,iter_next j,pow_succ]
    ring

theorem last_apart (n : ℕ) (H : Form k) :
    iter 3 n (tube α β H) = lineX α^(4*n)*tube α β (iter 0 n H) := by
  induction n generalizing H with
  | zero => simp
  | succ n ih =>
    rw [iter_next,jet3,iter_const _ _ _ (lp 3 4),ih,iter_next 0,mul_add,mul_one,pow_add]
    ring

theorem apart0 (n : ℕ) (H : Form k) :
    iter 0 n (tube α β H) =
    ∑ r ∈ range (n+1), (n.choose r : Form k) *
      (lineX α^(n-r) * tube α β (iter 0 (n-r) (iter 1 r H))) := by
  simpa only [one_mul,one_pow,mul_one] using
    apart (α:=α) (β:=β) 0 1 1 1 (by simp) (fun F => by rw [jet0,one_mul]) n H

theorem apart1 (n : ℕ) (H : Form k) :
    iter 1 n (tube α β H) =
    ∑ r ∈ range (n+1), (n.choose r : Form k) *
      (lineX α^(2*(n-r)) * (-2)^r * tube α β (iter 0 (n-r) (iter 2 r H))) :=
  apart 1 2 2 (-2) (by rw [map_neg,numeral,neg_zero]) jet1 n H

theorem apart2 (n : ℕ) (H : Form k) :
    iter 2 n (tube α β H) =
    ∑ r ∈ range (n+1), (n.choose r : Form k) *
      (lineX α^(3*(n-r)) * 6^r * tube α β (iter 0 (n-r) (iter 3 r H))) :=
  apart 2 3 3 6 (numeral 2 6) jet2 n H

theorem iter_num (i : Coord) (n m : ℕ) (F : Form k) :
    iter i n ((m:Form k)*F) = (m:Form k)*iter i n F := iter_const i n _ (pd_nat i m) F
theorem iter_line (i : Coord) (n m : ℕ) (F : Form k) :
    iter i n (lineX α^m*F) = lineX α^m*iter i n F := iter_const i n _ (lp i m) F

def amp (A : Cell) : Form k := (-2)^A.2.1*6^A.2.2

theorem expand (l : ℕ) (A : Cell) (ha : mass A ≤ l) (H : Form k) :
    iter 3 (l-mass A) (iter 2 A.2.2 (iter 1 A.2.1 (iter 0 A.1 (tube α β H)))) =
    ∑ B ∈ rect A, (mix A B : Form k) *
      (lineX α^(grade l A-wt B) * amp B * tube α β (sliceD l B H)) := by
  rcases A with ⟨b,c,d⟩
  have hs (i : Coord) (n r : ℕ) (F : Form k) :
      iter i n ((-2)^r*F) = (-2)^r*iter i n F := by
    apply iter_const
    rw [pderiv_pow,map_neg,numeral,neg_zero,mul_zero]
  have ht (i : Coord) (n r : ℕ) (F : Form k) :
      iter i n (6^r*F) = 6^r*iter i n F := by
    apply iter_const
    rw [pderiv_pow,numeral,mul_zero]
  simp only [rect,sum_product,apart0,iter_sum,iter_num,iter_line,apart1,mul_assoc,hs,apart2,
    ht,last_apart,mul_sum]
  refine sum_congr rfl fun a ha' => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mem_range,Nat.lt_succ_iff] at ha' hi hj
  simp only [slice_eq,mix,Nat.cast_mul,amp,grade,wt,mass] at ha ⊢
  rw [iter_move 3 0,iter_move 3 2,iter_move 3 0,iter_move 3 1,
    iter_move 2 0,iter_move 2 1,iter_join 0,iter_join 0,iter_join 0]
  rw [show l-(b+c+d)+(d-j)+(c-i)+(b-a)=l-(a+i+j) by omega,
    show b+2*c+3*d+4*(l-(b+c+d))-(a+2*i+3*j) =
      b-a+2*(c-i)+3*(d-j)+4*(l-(b+c+d)) by omega]
  simp only [pow_add]
  ac_rfl

def cols (u h : ℕ) : List Cell :=
  ((List.range (u+1)).flatMap fun b =>
    (List.range (u/2+1)).flatMap fun c =>
      (List.range (h+1)).map fun d => (b,c,d)).filter fun A => wt A ≤ u

theorem mem_cols {A : Cell} : A ∈ cols u h ↔ wt A ≤ u ∧ A.2.2 ≤ h := by
  rcases A with ⟨b,c,d⟩
  simp [cols,wt]
  omega

def peaks (u h : ℕ) := (cols u h).filter fun A => wt A = u

theorem mem_peaks {A : Cell} : A ∈ peaks u h ↔ wt A = u ∧ A.2.2 ≤ h := by
  simp only [peaks,List.mem_filter,mem_cols,decide_eq_true_eq]
  omega

theorem mix_zero {A B : Cell} (hn : B ∉ rect A) : mix A B = 0 := by
  rw [in_rect] at hn
  unfold mix
  rcases lt_or_ge A.1 B.1 with h|h
  · rw [Nat.choose_eq_zero_of_lt h,zero_mul,zero_mul]
  rcases lt_or_ge A.2.1 B.2.1 with h|h
  · rw [Nat.choose_eq_zero_of_lt h,mul_zero,zero_mul]
  rw [Nat.choose_eq_zero_of_lt (show A.2.2<B.2.2 by omega),mul_zero]

def linear {ι : Type} (R : List (ι × ℕ)) (f : ι → ℕ) : ℕ :=
  match R with
  | [] => 0
  | (x,a)::R => a*f x + linear R f

theorem linear_sum {ι : Type} (R : List (ι × ℕ)) (T : Finset Cell)
    (f : ι → Cell → ℕ) (W : Cell → Form k) {L : Form k}
    (h : ∀ t ∈ R, L ∣ ∑ B ∈ T, (f t.1 B : Form k)*W B) :
    L ∣ ∑ B ∈ T, (linear R (fun i => f i B) : Form k) * W B := by
  induction R with
  | nil => simp [linear]
  | cons t R ih =>
    rcases t with ⟨A,a⟩
    have hx := h (A,a) (List.mem_cons_self ..)
    simp only [linear,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem co_mod (n : ℕ) : ((n%2130706433 : ℕ) : Form k) = n := by
  have hc : (2130706433 : Form k) = 0 := by
    have hh : (2130706433 : k)=0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2130706433).mpr (dvd_refl _)
    rw [←map_ofNat (MvPolynomial.C (σ:=Coord) (R:=Polynomial k)),
      ←map_ofNat (Polynomial.C (R:=k)),hh,map_zero,map_zero]
  have he := congrArg (fun x : ℕ => (x : Form k)) (Nat.mod_add_div n 2130706433)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hc,zero_mul,add_zero] using he

/- Scale a row by t^(u+loss−grade). Every surviving column now has
the same t exponent across rows. Test a linear combination modulo
the characteristic. Terms below the index cutoff are already divisible
by the desired power. Only weight u contributes to the resulting form. -/
def weighted (α β : k) (l b : ℕ) (H : Form k) (A : Cell) :=
  lineX α^(b-wt A) * amp A * tube α β (sliceD l A H)

theorem local_row {A : Cell} (hu : Raw.index H ≤ u) (ht : Clipped.endWeight H ≤ h)
    (hp : lineX α^m ∣ tube α β H) (ha : mass A ≤ l) (hg : grade l A ≤ b) :
    lineX α^m ∣ ∑ B ∈ (cols u h).toFinset, (mix A B : Form k) * weighted α β l b H B := by
  have he := iter_clean 3 (l-mass A)
    (iter_clean 2 A.2.2 (iter_clean 1 A.2.1 (iter_clean 0 A.1 hp)))
  rw [expand l A ha] at he
  have hx := dvd_mul_of_dvd_left he (lineX α^(b-grade l A))
  rw [sum_mul] at hx
  let T := (cols u h).toFinset
  let f := fun B => (mix A B : Form k) * weighted α β l b H B
  have ha' : lineX α^m ∣ ∑ B ∈ rect A, f B := by
    refine hx.trans (dvd_of_eq (sum_congr rfl fun B hB => ?_))
    have hl : wt B ≤ grade l A := by
      rw [in_rect] at hB
      unfold grade wt
      omega
    dsimp only [f,weighted]
    rw [show b-wt B=grade l A-wt B+(b-grade l A) by omega,pow_add]
    ac_rfl
  have hb : (∑ B ∈ rect A, f B) = ∑ B ∈ rect A ∪ T, f B := by
    apply sum_subset subset_union_left
    intro B _ hB
    simp only [f,mix_zero hB,Nat.cast_zero,zero_mul]
  have hc : (∑ B ∈ T, f B) = ∑ B ∈ rect A ∪ T, f B := by
    apply sum_subset subset_union_right
    intro B _ hB
    simp only [T,List.mem_toFinset,mem_cols] at hB
    simp only [f,weighted,inactive hu ht hB,map_zero,mul_zero]
  rwa [hb,←hc] at ha'

structure Op where
  len : ℕ
  loss : ℕ
  gain : ℕ
  act : Cell → ℕ

def form (u h l : ℕ) (f : Cell → ℕ) (H : Form k) :=
  ∑ B ∈ (peaks u h).toFinset, (f B : Form k) * (amp B * sliceD l B H)

def Valid (u h : ℕ) (o : Op) : Prop :=
  (∀ B ∈ peaks u h, o.act B ≠ 0 → mass B ≤ o.len) ∧
  ∀ {k : Type} [Field k] [CharP k 2130706433] {H : Form k} {α β : k} {m : ℕ},
    Raw.index H ≤ u → Clipped.endWeight H ≤ h → lineX α^m ∣ tube α β H →
      lineX α^(min m (o.loss+o.gain)-o.loss) ∣ tube α β (form u h o.len o.act H)

def test (u h : ℕ) (o : Op) (R : List (Cell × ℕ)) : Bool :=
  R.all (fun r => decide (mass r.1 ≤ o.len ∧ grade o.len r.1 ≤ u+o.loss)) &&
  (cols u h).all (fun B =>
    if wt B = u then
      (linear R (fun A => mix A B) % 2130706433 == o.act B) &&
      (o.act B == 0 || decide (mass B ≤ o.len))
    else decide (wt B + o.gain ≤ u) || (linear R (fun A => mix A B) % 2130706433 == 0))

theorem tested {o : Op} {R : List (Cell × ℕ)} (htest : test u h o R = true) :
    Valid u h o := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at htest
  constructor
  · intro B hB hne
    have hb := htest.2 B ((List.mem_filter.mp hB).1)
    rw [if_pos (mem_peaks.mp hB).1] at hb
    simp [hne] at hb
    exact hb.2
  intro k _ _ H α β m hu ht hp
  let L := min m (o.loss+o.gain)
  let T := (cols u h).toFinset
  let f := fun B => (linear R (fun A => mix A B) : Form k) * weighted α β o.len (u+o.loss) H B
  have hfull : lineX α^L ∣ ∑ B ∈ T, f B :=
    linear_sum R T mix _ (fun r hr =>
      local_row hu ht ((pow_dvd_pow _ (min_le_left m _)).trans hp)
        (htest.1 r hr).1 (htest.1 r hr).2)
  let U := (peaks u h).toFinset
  have hsub : U ⊆ T := by
    intro B hb
    simp only [U,peaks,List.mem_toFinset,List.mem_filter] at hb
    exact List.mem_toFinset.mpr hb.1
  have hl : lineX α^L ∣ ∑ B ∈ T \ U, f B := by
    refine Finset.dvd_sum fun B hb => ?_
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    have hn' : wt B ≠ u := by
      simp only [U,peaks,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at hn
      exact fun he => hn ⟨List.mem_toFinset.mp hb,he⟩
    have hh := htest.2 B (List.mem_toFinset.mp hb)
    simp only [if_neg hn',Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    rcases hh with hh|hh
    · apply dvd_mul_of_dvd_right
      unfold weighted
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by unfold L; omega)) _) _
    simp only [f,←co_mod (k:=k) (linear R _),hh,Nat.cast_zero,zero_mul,dvd_zero]
  rw [←sum_sdiff hsub] at hfull
  have htop := (dvd_add_right hl).mp hfull
  apply cancel_line (m:=L) (w:=o.loss)
  rw [form,map_sum,mul_sum]
  refine htop.trans (dvd_of_eq (sum_congr rfl fun B hb => ?_))
  have hh := htest.2 B (List.mem_toFinset.mp (hsub hb))
  have hw := (mem_peaks.mp (List.mem_toFinset.mp hb)).1
  simp only [if_pos hw,Bool.and_eq_true,beq_iff_eq] at hh
  simp only [f,weighted,hw,Nat.add_sub_cancel_left,map_mul,map_natCast,amp,map_neg,map_pow,map_ofNat]
  rw [←co_mod (k:=k) (linear R _),hh.1]
  ac_rfl

/- Full index consumption leaves a polynomial in coordinate zero.
Each derivative in that coordinate loses at most one local order.
Off the agreement set we thus retain gain − (q − l) orders. On the
agreement set read_order retains all of gain, less the local deficit.
Trace.second_reserve supplies the model for the regular_section argument. -/
theorem flat_tube (hi : Raw.index F ≤ 0) (hp : lineX α^m ∣ tube α β F) (r : ℕ) :
    lineX α^(m-r) ∣ tube α β (iter 0 r F) := by
  induction r generalizing F m with
  | zero => simpa only [Nat.sub_zero,iter_zero] using hp
  | succ r ih =>
    have hi' : Raw.index (pd 0 F) ≤ 0 := index_lo 0 hi
    have he := partial_local 0 hp
    have hz : pd 1 F=0 := gone (hi.trans_lt (by decide : 0 < (1:Coord).val))
    rw [jet0,hz,map_zero,add_zero] at he
    have hx := ih hi' (cancel_line he)
    rw [iter_next,show m-(r+1)=m-1-r by omega]
    exact hx

theorem gain_order (hi : Raw.index F ≤ 0) (hd : F.totalDegree ≤ a) (ha : a ≤ 14)
    (hp : lineX α^m ∣ tube α β F) : lineX α^(m-a) ∣ F :=
  lift_dvd hi hd ha fun j hj =>
    (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_tube hi hp j)

theorem total_order {μ : I → ℕ} (hi : Raw.index F ≤ 0) (hd : F.totalDegree ≤ a)
    (ha : a ≤ 14) (hp : ∀ i, lineX (grid ρ i)^(v-(m-μ i)) ∣ tube (grid ρ i) (word ρ fam i) F)
    (hn : eval (state P) F ≠ 0) (hc : J.card=178324)
    (hs : ∀ i ∈ J, Polynomial.eval (grid ρ i) P = word ρ fam i) :
    v*178324 + (v-a)*83820 ≤ (∑ i,(m-μ i)) + (eval (state P) F).natDegree := by
  let z := fun i => if i∈J then v-(m-μ i) else v-(m-μ i)-a
  have hroot (i : I) : localX (grid ρ i)^z i ∣ eval (state P) F := by
    unfold z
    split
    next hj => exact read_order (hs i hj) (hp i)
    obtain ⟨G,hg⟩ := gain_order hi hd ha (hp i)
    rw [hg,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right ..
  have hr := roots_bound (J:=univ) (μ:=z) (grid_inj ρ) hn (fun i _ => hroot i)
  have hu' : (∑ _ : I,(v-a)) = (v-a)*262144 := by simp [IRSProfile.card_index,mul_comm]
  have hj : (∑ i : I, if i∈J then v-(v-a) else 0) = (v-(v-a))*178324 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  refine le_trans ?_ (Nat.add_le_add_left hr _)
  rw [show v*178324 + (v-a)*83820 = (v-a)*262144 + (v-(v-a))*178324 by omega,
    ←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _ => by unfold z; split <;> omega)

def Level (H : Form k) (u q : ℕ) := ∀ x ∈ H.support, ord x=u → x.degree ≤ q

theorem amp_const (B : Cell) :
    (amp B : Form k) = C (Polynomial.C ((-2:k)^B.2.1*6^B.2.2)) := by
  simp only [amp,map_mul,map_pow,map_neg,map_ofNat]

theorem form_size {o : Op} (ho : Valid u h o) (hu : Raw.index H ≤ u) (hq : Level H u q) :
    Raw.index (form u h o.len o.act H) ≤ 0 ∧
    (form u h o.len o.act H).totalDegree ≤ q-o.len := by
  have key (x : Shape) (hx : x ∈ (form u h o.len o.act H).support) :
      ord x ≤ 0 ∧ x.degree ≤ q-o.len := by
    unfold form at hx
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp (MvPolynomial.support_sum hx)
    have hb := List.mem_toFinset.mp hB
    have he := mem_support_iff.mp hx
    have ha : o.act B ≠ 0 := by
      intro hn
      simp [hn] at hx
    rw [amp_const,←map_natCast (C (σ:=Coord) (R:=Polynomial k)),coeff_C_mul,coeff_C_mul] at he
    have hy := slice_mem (mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul he)))
    have hw := (mem_peaks.mp hb).1
    have hz := (Finset.le_sup (f:=fun x : Shape => ord x) hy).trans hu
    have heq : ord (x+idx o.len B)=ord x+wt B := by
      simp only [ord_eq,Finsupp.add_apply,idx1,idx2,idx3,wt]; omega
    rw [heq] at hz
    have hv := hq _ hy (by rw [heq]; omega)
    rw [map_add Finsupp.degree,idx_deg _ B (ho.1 B hb ha)] at hv
    omega
  exact ⟨Finset.sup_le fun x hx => (key x hx).1, Finset.sup_le fun x hx => (key x hx).2⟩

theorem read_height {o : Op} (ho : Valid u h o) (hp : P.natDegree ≤ d) :
    (eval (state P) (form u h o.len o.act H)).natDegree ≤ altitude d H - o.len*d := by
  rw [form,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun B hb => ?_
  by_cases ha : o.act B=0
  · simp [ha]
  by_cases hn : sliceD o.len B H = 0
  · simp [hn]
  have hx := cut_cost hn d
  rw [idx_deg _ B (ho.1 B (List.mem_toFinset.mp hb) ha)] at hx
  rw [amp_const,←map_natCast (C (σ:=Coord) (R:=Polynomial k)),map_mul,map_mul,
    eval_C,eval_C,←map_natCast (Polynomial.C (R:=k))]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  exact (read_degree hp _).trans (Nat.le_sub_of_add_le hx)

def gain (o : Op) (m : ℕ) := min (m-o.loss) o.gain

def fee (o : Op) (m q : ℕ) :=
  o.len*132078 + gain o m*178324 + (gain o m-(q-o.len))*83820

def budget (μ : I → ℕ) (D : Polynomial k) (H : Form k) (m : ℕ) :=
  (∑ i,(m-μ i)) + altitude (131071+D.natDegree) H + 15*(1007-D.natDegree)

theorem unit_price (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : u=Raw.index H) (hu' : 0<u) (ht : Clipped.endWeight H ≤ h)
    (hq : Level H u q) (hq' : q ≤ 15) (hd : q≤H.totalDegree)
    {o : Op} (ho : Valid u h o) (hl : o.len ≤ q) (ha : q-o.len ≤ 14)
    (hn : form u h o.len o.act H ≠ 0) (m : ℕ) :
    fee o m q ≤ budget μ D H m := by
  let F := form u h o.len o.act H
  obtain ⟨hi,hb⟩ := form_size ho hu.ge hq
  have hnd : ¬ H ∣ F := by
    intro he
    have := Raw.index_factor hn he
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb.trans (ha.trans (by decide : 14≤256)),hi.trans (by decide : 0≤111)⟩)
      hnd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hhot (i : I) : lineX (grid ρ i)^(gain o m-(m-μ i)) ∣
      tube (grid ρ i) (word ρ fam i) F := by
    exact (pow_dvd_pow _ (show gain o m-(m-μ i) ≤ min (μ i) (o.loss+o.gain)-o.loss by
      unfold gain; omega)).trans (ho.2 hu.ge ht (hp i).divides)
  have hr := total_order hi hb ha hhot hne hc hs
  have hc' := read_height (H:=H) (P:=(fam.g z).map ρ) ho ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
  have hz' : H≠0 := by
    intro he
    rw [he] at hu
    simp [Raw.index,weightedTotalDegree] at hu
    omega
  have halt := altitude_degree (131071+D.natDegree) hz'
  have hlow := Nat.mul_le_mul_left (131071+D.natDegree) (hl.trans hd)
  rw [Nat.mul_comm _ o.len] at hlow
  have ht' := Nat.mul_le_mul_right (1007-D.natDegree) (hl.trans hq')
  have he : o.len*132078=o.len*(131071+D.natDegree)+o.len*(1007-D.natDegree) := by
    rw [←Nat.mul_add,show 131071+D.natDegree+(1007-D.natDegree)=132078 by have := τ.short; omega]
  change _ ≤ _ + (eval (state ((fam.g z).map ρ)) (form u h o.len o.act H)).natDegree at hr
  have hh' := hr.trans (Nat.add_le_add_left hc' _)
  have hlow' := hlow.trans halt
  unfold fee budget
  rw [he]
  clear * - hh' hlow' ht'
  omega

/- A left inverse on the permitted columns certifies that at least one
operator of sufficient price detects a nonzero leading coefficient.
All witness calculations take place in the kernel. -/
abbrev Cert (u h : ℕ) := {o : Op // Valid u h o}

def Rank (u h m q cap price : ℕ) : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2130706433] (vec : Cell → Form k),
  (∀ B ∈ peaks u h, vec B ≠ 0 → mass B ≤ cap) →
  (∃ B ∈ peaks u h, vec B ≠ 0) →
  ∃ o : Cert u h, o.val.len ≤ q ∧ q-o.val.len ≤ 14 ∧ price ≤ fee o.val m q ∧
    (∑ B ∈ (peaks u h).toFinset, (o.val.act B : Form k)*vec B) ≠ 0

def RankTest (u h m q cap price : ℕ) (W : Cell → List (Cert u h × ℕ)) : Bool :=
  (peaks u h).all fun A =>
    decide (cap < mass A) ||
    ((W A).all (fun t => decide (t.1.val.len ≤ q ∧ q-t.1.val.len ≤ 14 ∧ price ≤ fee t.1.val m q)) &&
    (peaks u h).all (fun B => decide (cap < mass B) ||
      linear (W A) (fun t => t.val.act B) % 2130706433 ==
      (if A.1 = B.1 ∧ A.2.1=B.2.1 ∧ A.2.2=B.2.2 then 1 else 0)))

theorem ranked {W : Cell → List (Cert u h × ℕ)} (ht : RankTest u h m q s n W = true) :
    Rank u h m q s n := by
  intro k _ _ vec hs hz
  obtain ⟨A,ha,hne⟩ := hz
  have hle := hs A ha hne
  have ht' := List.all_eq_true.mp ht A ha
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ht'
  obtain ⟨hr,hc⟩ := ht'.resolve_left (Nat.not_lt.mpr hle)
  by_contra! hzero
  have he (t : Cert u h × ℕ) (hh : t ∈ W A) :
      (0 : Form k) ∣ ∑ B ∈ (peaks u h).toFinset, (t.1.val.act B : Form k)*vec B := by
    obtain ⟨hb,hd,hf⟩ := hr t hh
    rw [hzero _ hb hd hf,zero_dvd_iff]
  have hh := linear_sum (W A) (peaks u h).toFinset (fun t B => t.val.act B) vec he
  rw [zero_dvd_iff] at hh
  apply hne
  refine Eq.trans ?_ hh
  rw [sum_eq_single_of_mem A (List.mem_toFinset.mpr ha)]
  · have he' := (hc A ha).resolve_left (Nat.not_lt.mpr hle)
    rw [←co_mod (k:=k) (linear _ _),he',if_pos ⟨rfl,rfl,rfl⟩,Nat.cast_one,one_mul]
  intro B hb hba
  have hb' := List.mem_toFinset.mp hb
  by_cases hbz : vec B=0
  · rw [hbz,mul_zero]
  have hno : ¬ (A.1=B.1 ∧ A.2.1=B.2.1 ∧ A.2.2=B.2.2) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact hba (Prod.ext h₁ (Prod.ext h₂ h₃)).symm
  have he' := (hc B hb').resolve_left (Nat.not_lt.mpr (hs _ hb' hbz))
  rw [←co_mod (k:=k) (linear _ _),he',if_neg hno,Nat.cast_zero,zero_mul]

/- Differentiating the result q − l more times in coordinate zero
gives the same column vector for every length l. This lets a single
rank certificate combine rows of different lengths and losses. -/
def front (q : ℕ) (H : Form k) (B : Cell) : Form k :=
  if mass B ≤ q then amp B * sliceD q B H else 0

theorem lead_eq {o : Op} (ho : Valid u h o) (hl : o.len≤q) :
    iter 0 (q-o.len) (form u h o.len o.act H) =
      ∑ B ∈ (peaks u h).toFinset, (o.act B : Form k)*front q H B := by
  rw [form,iter_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [iter_num]
  by_cases ha : o.act B=0
  · simp only [ha,Nat.cast_zero,zero_mul]
  have he := ho.1 B (List.mem_toFinset.mp hB) ha
  rw [front,if_pos (he.trans hl),amp_const,iter_factor,slice_eq,slice_eq,iter_join,
    show q-o.len+(o.len-mass B)=q-mass B by omega]

theorem amp_ne (B : Cell) : (amp B : Form k) ≠ 0 := by
  have ha : (2:Form k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (small_unit (k:=k) (n:=2) (by decide) (by decide)).ne_zero
  have hb : (6:Form k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (small_unit (k:=k) (n:=6) (by decide) (by decide)).ne_zero
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ha)) (pow_ne_zero _ hb)

theorem front_ne (hx : x ∈ H.support) (hu : ord x=u) (ht : Clipped.endWeight H≤h)
    (hd : x.degree=q) (hq : q≤15) : ∃ B ∈ peaks u h, front q H B ≠ 0 := by
  let B := (x 1,x 2,x 3)
  have hl : mass B ≤ q := by rw [deg_eq] at hd; dsimp [mass,B]; omega
  have hi : idx q B = x := by
    rw [deg_eq] at hd
    ext i
    fin_cases i <;> change idx q B _ = x _ <;> simp [B,mass] <;> omega
  have hb := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
  rw [Clipped.tag_eq] at hb
  rw [ord_eq] at hu
  refine ⟨B,mem_peaks.mpr ⟨hu,hb⟩,?_⟩
  rw [front,if_pos hl,sliceD,hi]
  exact mul_ne_zero (amp_ne _) (cut_ne hx (by omega))

theorem front_cap (hs : topSlope H=b+j) (B : Cell) (hb : B ∈ peaks u h)
    (hne : front q H B ≠ 0) : mass B ≤ min u (min q (b+j-q)) := by
  unfold front at hne
  split at hne
  next hl =>
    obtain ⟨y,hy⟩ := support_nonempty.mpr (right_ne_zero_of_mul hne)
    have hx := slice_mem hy
    have hz := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs.le
    rw [slope_eq,map_add Finsupp.degree,idx_deg _ _ hl] at hz
    simp only [Finsupp.add_apply,idx1,idx2,idx3] at hz
    have hw := (mem_peaks.mp hb).1
    unfold wt at hw
    unfold mass at *
    omega
  contradiction

theorem price_of_rank (τ : Trace ρ fam D S) (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : u=Raw.index H) (hu' : 0<u) (ht : Clipped.endWeight H ≤ h)
    (hs : topSlope H=b+j) (hq : Level H u q) (hq' : q ≤ 15)
    (hx : x ∈ H.support) (hw : ord x=u) (hd : x.degree=q)
    (hr : Rank u h m q s n) (hc : min u (min q (b+j-q)) ≤ s) :
    n ≤ budget μ D H m := by
  obtain ⟨o,hl,ha,hp',hne⟩ := hr (front q H)
    (fun B hB hne => (front_cap hs B hB hne).trans hc) (front_ne hx hw ht hd hq')
  rw [←lead_eq o.property hl] at hne
  exact hp'.trans (unit_price τ g hh hp hu hu' ht hq hq' (hd.ge.trans (le_totalDegree hx))
    o.property hl ha (iter_source 0 hne) m)

/- Check each offered floor at every possible maximal degree q of the
weight-u part. The slope and parity restrictions are used only here
and in the rank certificates, never in the local expansion. -/
structure Packet (u h m : ℕ) where
  q : ℕ
  cap : ℕ
  val : ℕ
  done' : Rank u h m q cap val

structure Offer where
  u : ℕ
  h : ℕ
  m : ℕ
  b : ℕ
  j : ℕ
  p : ℕ
  val : ℕ

def possible (r : Offer) (q : ℕ) :=
  let c := min r.u (min q (r.b+r.j-q))
  r.u ≤ 3*c ∧ r.u ≤ 2*c+r.h ∧ (r.p=1 → q%2=0) ∧ (r.p=2 → q%2=1)

instance (r : Offer) (q : ℕ) : Decidable (possible r q) := by
  unfold possible
  dsimp only
  infer_instance

def approved (r : Offer) :=
  (r.h=1 ∨ r.h=2) ∧ 0<r.u ∧ r.b≤15 ∧ (r.p=1 ∨ r.p=2 → r.u=6) ∧
  ∀ q≤r.b, possible r q → r.val ≤ q*132078 ∨
    ∃ s n, min r.u (min q (r.b+r.j-q)) ≤ s ∧ r.val ≤ n ∧ Rank r.u r.h r.m q s n

def approveTest (r : Offer) (L : List (Packet r.u r.h r.m)) : Bool :=
  decide ((r.h=1 ∨ r.h=2) ∧ 0<r.u ∧ r.b≤15 ∧ (r.p=1 ∨ r.p=2 → r.u=6)) &&
  (List.range (r.b+1)).all (fun q =>
    decide (¬ possible r q) || (decide (r.val ≤ q*132078) ||
      L.any (fun z => decide (q=z.q ∧ min r.u (min q (r.b+r.j-q)) ≤ z.cap ∧ r.val ≤ z.val))))

theorem approve {r : Offer} {L : List (Packet r.u r.h r.m)} (ht : approveTest r L=true) :
    approved r := by
  simp only [approveTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,Bool.or_eq_true,List.any_eq_true] at ht
  obtain ⟨⟨ha,hb,hc,hd⟩,ht⟩ := ht
  refine ⟨ha,hb,hc,hd,fun q hq hp => ?_⟩
  rcases (ht q hq).resolve_left (not_not.mpr hp) with h|⟨z,_,he,hs,hv⟩
  · exact Or.inl h
  subst q
  exact Or.inr ⟨z.cap,z.val,hs,hv,z.done'⟩

theorem offer_bound (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) {r : Offer} (hr : approved r)
    (hb : r.b=H.totalDegree) (hu : r.u=Raw.index H)
    (hs : topSlope H=r.b+r.j)
    (hD : r.h=2 → Clipped.endWeight H=2)
    (hL : r.h=1 → Clipped.endWeight H≤1)
    (hE : r.p=1 → r.b≤13 ∧ summit H%2=0)
    (hO : r.p=2 → r.b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    r.val ≤ budget μ D H r.m := by
  obtain ⟨hf,hpos,hsmall,hpar,hcases⟩ := hr
  have ht : Clipped.endWeight H ≤ r.h := by
    rcases hf with hf|hf
    · exact (hL hf).trans hf.ge
    · exact (hD hf).le.trans hf.ge
  have hn : H≠0 := by
    intro he
    rw [he] at hu
    simp [Raw.index,weightedTotalDegree] at hu
    omega
  obtain ⟨y,hy,hy'⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun x => ord x)
  have hex : (H.support.filter fun x => ord x=r.u).Nonempty :=
    ⟨y,mem_filter.mpr ⟨hy,hy'.symm.trans hu.symm⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ (fun x => x.degree) hex
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  have hq : Level H r.u x.degree := fun v hv he => hmax v (mem_filter.mpr ⟨hv,he⟩)
  have hq' := (le_totalDegree hx).trans hb.ge
  have hm (he : r.u=6) : summit H=x.degree := by
    unfold summit
    rw [←he]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hx,hw⟩))
  have hvalid : possible r x.degree := by
    have hf' := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs.le
    have h₃ := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
    rw [Clipped.tag_eq] at h₃
    rw [slope_eq] at hf'
    rw [ord_eq] at hw
    have hdeg := deg_eq x
    refine ⟨by omega,by omega,fun h => ?_,fun h => ?_⟩
    · rw [←hm (hpar (.inl h))]
      exact (hE h).2
    rw [←hm (hpar (.inr h))]
    exact (hO h).2
  rcases hcases x.degree hq' hvalid with halt|⟨s,n,hc,hv,hr⟩
  · have hw' := altitude_degree (131071+D.natDegree) hn
    rw [Nat.mul_comm] at hw'
    have le := Nat.mul_le_mul_right (131071+D.natDegree) (le_totalDegree hx)
    have ht' := Nat.mul_le_mul_right (1007-D.natDegree) (hq'.trans hsmall)
    have he : x.degree*132078 = x.degree*(131071+D.natDegree)+x.degree*(1007-D.natDegree) := by
      rw [←Nat.mul_add,show 131071+D.natDegree+(1007-D.natDegree)=132078 by have := τ.short; omega]
    unfold budget
    rw [he] at halt
    exact halt.trans (Nat.add_le_add ((le.trans hw').trans (Nat.le_add_left _ _)) ht')
  exact hv.trans (price_of_rank τ g hh hp hu hpos ht hs hq (hq'.trans hsmall) hx hw rfl hr hc)

abbrev Award := {r : Offer // approved r}

def lookup (b u family parity j m : ℕ) : List Award → ℕ
  | [] => 0
  | a::as =>
    if a.val.b=b ∧ a.val.u=u ∧ a.val.h=family ∧ a.val.p=parity ∧ a.val.j=j ∧ a.val.m=m
    then a.val.val else lookup b u family parity j m as

theorem lookup_bound (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) {b u family parity j : ℕ}
    (hb : b=H.totalDegree) (hu : u=Raw.index H)
    (hs : topSlope H=b+j)
    (hD : family=2 → Clipped.endWeight H=2)
    (hL : family=1 → Clipped.endWeight H≤1)
    (hE : parity=1 → b≤13 ∧ summit H%2=0)
    (hO : parity=2 → b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (m : ℕ) (L : List Award) :
    lookup b u family parity j m L ≤ budget μ D H m := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [lookup]
    split
    next he =>
      rcases he with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact offer_bound τ g hh a.property hb hu hs hD hL hE hO hp
    exact ih

/- Local operator certificates. -/
def op0 : Cert 6 1 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,0,3),2130706432),((0,1,2),3),((0,2,1),2130706430),((0,3,0),1)]) (by decide +kernel)⟩

def op1 : Cert 6 1 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,1,1),2130706432),((0,1,2),1),((0,2,0),1),((0,2,1),2130706432),((1,0,0),1),((1,0,1),2130706432),((1,1,0),2130706432),((1,1,1),1)]) (by decide +kernel)⟩

def op2 : Cert 6 1 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,3,0),1),((0,3,1),2130706432),((1,1,1),2130706430),((1,1,2),3),((2,0,0),3),((2,0,1),2130706430),((3,0,0),2130706432),((3,0,1),1)]) (by decide +kernel)⟩

def op3 : Cert 6 1 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,2,2),1),((0,3,1),2130706431),((0,4,0),1),((1,0,3),2130706431),((1,1,1),2),((1,1,2),2),((1,2,0),2130706431),((2,0,0),2130706430),((2,0,1),4),((2,1,0),2),((2,1,1),2130706429),((2,2,0),1)]) (by decide +kernel)⟩

def op4 : Cert 6 1 :=
  ⟨⟨6,5,6,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706413 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706313 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 90 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 60 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706403 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((1,5,0),2130706427),((2,3,1),2130706373),((2,4,0),75),((3,1,2),2130706373),((3,2,0),2130706373),((3,2,1),300),((3,3,0),2130706233),((4,0,1),2130706403),((4,0,2),75),((4,1,0),120),((4,1,1),2130706133),((4,2,0),150),((5,0,0),2130706397),((5,0,1),60),((5,1,0),2130706403),((6,0,0),1)]) (by decide +kernel)⟩

def op5 : Cert 6 1 :=
  ⟨⟨5,4,6,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 12 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706427 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706429 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,5,0),1278423860),((1,3,1),4),((1,4,0),2130706429),((2,1,2),6),((2,2,0),6),((2,2,1),2130706409),((2,3,0),12),((3,0,1),4),((3,0,2),2130706425),((3,1,0),2130706421),((3,1,1),24),((3,2,0),2130706425),((4,0,0),3),((4,0,1),2130706429),((4,1,0),1)]) (by decide +kernel)⟩

def op6 : Cert 6 1 :=
  ⟨⟨7,6,6,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706428 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706403 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 30 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 20 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706418 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,5,0),2130706430),((3,3,1),2130706413),((3,4,0),30),((4,1,2),2130706418),((4,2,0),2130706418),((4,2,1),90),((4,3,0),2130706358),((5,0,1),2130706427),((5,0,2),18),((5,1,0),30),((5,1,1),2130706343),((5,2,0),60),((6,0,0),2130706423),((6,0,1),20),((6,1,0),2130706418),((7,0,0),1217546534)]) (by decide +kernel)⟩

def op7 : Cert 6 1 :=
  ⟨⟨9,6,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1846612242 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 426141286 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,3,0),1846612242),((7,2,0),1034914553),((8,0,0),1902416458),((8,1,0),913159900),((9,0,0),1515169019)]) (by decide +kernel)⟩

def op8 : Cert 6 1 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 228289975 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1521933166 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,3,0),228289975),((9,2,0),101462211),((10,0,0),1344374297),((10,1,0),1242912086),((11,0,0),793250014)]) (by decide +kernel)⟩

def op9 : Cert 6 1 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1014622111 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353216 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,3,0),1014622111),((8,2,0),266338304),((9,0,0),820152873),((9,1,0),684869925),((10,0,0),820152873)]) (by decide +kernel)⟩

def op10 : Cert 6 1 :=
  ⟨⟨4,3,6,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706427 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353218 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,3,1),2130706432),((0,4,0),532676609),((1,1,2),2130706430),((1,2,0),2130706430),((1,2,1),9),((1,3,0),2130706430),((2,0,1),2130706430),((2,0,2),1065353221),((2,1,0),6),((2,1,1),2130706424),((2,2,0),1065353218),((3,0,0),2130706432),((3,0,1),1)]) (by decide +kernel)⟩

def op11 : Cert 6 1 :=
  ⟨⟨7,5,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470957 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 10 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 710235471 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706428 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,2,1),2130706428),((4,3,0),1420470957),((5,0,2),2130706432),((5,1,0),2130706429),((5,1,1),10),((6,0,0),1420470958),((6,0,1),1420470952),((6,1,0),2130706431),((7,0,0),507311056)]) (by decide +kernel)⟩

def op12 : Cert 6 1 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 4 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470952 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1420470952 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,2,1),2130706431),((5,3,0),1420470956),((6,0,2),1420470955),((6,1,0),1420470954),((6,1,1),4),((7,0,0),1116084323),((7,0,1),1521933165),((7,1,0),1014622110),((8,0,0),1268277639)]) (by decide +kernel)⟩

def op13 : Cert 6 1 :=
  ⟨⟨3,2,6,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 355117739 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,1,2),1065353217),((0,2,0),1065353217),((0,2,1),2130706432),((0,3,0),355117739),((1,0,1),1),((1,0,2),2130706432),((1,1,0),2130706432),((1,1,1),1)]) (by decide +kernel)⟩

def op14 : Cert 6 1 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,2,1),2130706432),((6,3,0),710235478),((7,0,2),1217546533),((7,1,0),608773266),((7,1,1),2),((8,0,0),608773267),((8,0,1),1598029824),((8,1,0),837063241),((9,0,0),321297002)]) (by decide +kernel)⟩

def op15 : Cert 6 1 :=
  ⟨⟨6,5,4,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235477 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706425 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,3,1),710235477),((3,1,2),2130706429),((3,2,0),2130706427),((3,2,1),10),((4,0,1),2130706427),((4,0,2),7),((4,1,0),11),((4,1,1),2130706423),((4,2,0),2130706431),((5,0,0),1988659336),((5,0,1),1420470956),((5,1,0),852282574)]) (by decide +kernel)⟩

def op16 : Cert 6 1 :=
  ⟨⟨8,5,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 639211930 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1598029824 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,3,0),639211930),((6,2,0),532676608),((7,0,0),1674126483),((7,1,0),1278423860),((8,0,0),1449641341)]) (by decide +kernel)⟩

def op17 : Cert 6 1 :=
  ⟨⟨8,5,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,0,0),304386633),((8,0,0),684869925)]) (by decide +kernel)⟩

def op18 : Cert 6 1 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,0,0),1116084322),((10,0,0),1572664272)]) (by decide +kernel)⟩

def op19 : Cert 6 1 :=
  ⟨⟨5,4,4,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 4 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,5,0),923306121),((2,1,2),2),((2,2,0),3),((2,2,1),2130706429),((3,0,1),710235483),((3,0,2),710235473),((3,1,0),1420470950),((3,1,1),4),((3,2,0),1420470956)]) (by decide +kernel)⟩

def op20 : Cert 6 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1927782011 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159901 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470954 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,2,1),608773266),((7,3,0),1927782011),((8,0,2),1674126483),((8,1,0),304386633),((8,1,1),913159901),((9,0,0),1893961274),((9,0,1),473490318),((9,1,0),1420470955),((10,0,0),388938476)]) (by decide +kernel)⟩

def op21 : Cert 6 1 :=
  ⟨⟨8,7,4,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 852282573 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1704565144 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,3,1),1420470955),((5,1,2),852282572),((5,2,0),1278423858),((5,2,1),426141290),((5,3,0),1562518051),((6,0,1),852282572),((6,0,2),852282575),((6,1,0),426141290),((6,1,1),1704565143),((6,2,0),2130706432),((7,0,0),162339537),((7,0,1),710235478),((7,1,0),1521933167),((8,0,0),558042161)]) (by decide +kernel)⟩

def op22 : Cert 6 1 :=
  ⟨⟨7,5,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 4 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706430 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 710235475 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,4,0),1065353216),((4,2,1),2130706431),((4,3,0),1420470958),((5,0,2),1704565146),((5,1,0),2130706432),((5,1,1),4),((5,2,0),2130706430),((6,0,0),1420470956),((6,0,1),1420470954),((6,1,0),852282574),((7,0,0),1298716302)]) (by decide +kernel)⟩

def op23 : Cert 6 1 :=
  ⟨⟨8,7,5,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 4 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 24 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706418 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706423 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,3,1),10),((4,4,0),1065353209),((5,1,2),12),((5,2,0),12),((5,2,1),2130706379),((5,3,0),24),((6,0,1),6),((6,0,2),2130706418),((6,1,0),2130706409),((6,1,1),54),((6,2,0),2130706418),((7,0,0),913159907),((7,0,1),2130706423),((8,0,0),1293643192)]) (by decide +kernel)⟩

def op24 : Cert 6 1 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1471202061 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 304386634 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1014622110 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 710235476 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,2,1),1978513116),((8,3,0),1471202061),((9,0,2),1640305746),((9,1,0),169103685),((9,1,1),304386634),((10,0,0),1995423485),((10,0,1),304386633),((10,1,0),236745159),((11,0,0),1108397791)]) (by decide +kernel)⟩

def op25 : Cert 6 1 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1834774984 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 799014912 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,3,0),1834774984),((10,2,0),585944269),((11,0,0),80708577),((11,1,0),1846612242),((12,0,0),479677976)]) (by decide +kernel)⟩

def op26 : Cert 6 1 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 994329669 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1704565148 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1278423858 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 426141285 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,4,0),213070643),((6,2,1),1278423859),((6,3,0),142047097),((7,0,2),1400178513),((7,1,0),304386633),((7,1,1),1704565148),((7,2,0),1278423858),((8,0,0),1369739850),((8,0,1),426141286),((8,1,0),1978513117),((9,0,0),1378195034)]) (by decide +kernel)⟩

def op27 : Cert 6 1 :=
  ⟨⟨11,6,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,1,0),740674141),((11,0,0),631832860)]) (by decide +kernel)⟩

def op28 : Cert 6 1 :=
  ⟨⟨11,7,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,0,1),1828856355),((11,0,0),1105707505)]) (by decide +kernel)⟩

def op29 : Cert 6 1 :=
  ⟨⟨4,3,4,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 8 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,4,0),355117739),((1,1,2),4),((1,2,0),6),((1,2,1),2130706425),((2,0,1),2130706425),((2,1,0),2130706423),((2,1,1),8),((2,2,0),1)]) (by decide +kernel)⟩

def op30 : Cert 6 1 :=
  ⟨⟨6,4,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470962 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 40 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706413 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706423 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,2,1),2130706413),((3,3,0),1420470962),((4,0,2),2130706428),((4,1,0),2130706413),((4,1,1),40),((5,0,0),12),((5,0,1),2130706421),((5,1,0),2130706427),((6,0,0),1)]) (by decide +kernel)⟩

def op31 : Cert 6 1 :=
  ⟨⟨7,5,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((5,0,2),1171888538),((6,0,0),1171888538),((6,0,1),1278423860),((7,0,0),2085048438)]) (by decide +kernel)⟩

def op32 : Cert 6 1 :=
  ⟨⟨12,9,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,1,1),639211930),((11,0,1),2053226199),((11,1,0),1530234620),((12,0,0),1646454971)]) (by decide +kernel)⟩

def op33 : Cert 6 1 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 913159900 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1217546534 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 304386632 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1217546532 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,4,0),760966583),((8,2,1),1521933166),((8,3,0),1),((9,0,2),1116084322),((9,1,0),659504372),((9,1,1),1217546534),((9,2,0),304386632),((10,0,0),2029244222),((10,0,1),2069829106),((10,1,0),1988659338),((11,0,0),564960039)]) (by decide +kernel)⟩

def op34 : Cert 6 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1927782011 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159901 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353215 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470954 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,4,0),532676608),((7,2,1),608773266),((7,3,0),1927782012),((8,0,2),1674126483),((8,1,0),989256558),((8,1,1),913159901),((8,2,0),1065353215),((9,0,0),651049188),((9,0,1),473490318),((9,1,0),177558870),((10,0,0),985028966)]) (by decide +kernel)⟩

def op35 : Cert 6 1 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 426141287 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 426141289 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 532676606 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,4,0),799014912),((5,2,1),852282572),((5,3,0),1491494505),((6,0,2),852282573),((6,1,0),1065353216),((6,1,1),426141289),((6,2,0),532676606),((7,0,0),152193317),((7,0,1),913159899),((7,1,0),304386634),((8,0,0),315801132)]) (by decide +kernel)⟩

def op36 : Cert 6 1 :=
  ⟨⟨9,4,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,1,0),91315990),((9,0,0),1390032292)]) (by decide +kernel)⟩

def op37 : Cert 6 1 :=
  ⟨⟨9,5,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,0,1),1179498204),((9,0,0),1737540365)]) (by decide +kernel)⟩

def op38 : Cert 6 1 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,0,0),558042161),((11,0,0),470415706)]) (by decide +kernel)⟩

def op39 : Cert 6 1 :=
  ⟨⟨9,6,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,0,0),1445836508),((9,0,0),1014622111)]) (by decide +kernel)⟩

def op40 : Cert 6 1 :=
  ⟨⟨9,6,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((7,1,1),913159900),((8,0,1),494628279),((8,1,0),1674126483),((9,0,0),621456043)]) (by decide +kernel)⟩

def op41 : Cert 6 1 :=
  ⟨⟨10,7,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,1,1),1864368129),((9,0,1),887794347),((9,1,0),1805181839),((10,0,0),1231074828)]) (by decide +kernel)⟩

def op42 : Cert 6 1 :=
  ⟨⟨13,10,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((11,1,1),1162203509),((12,0,1),726377193),((12,1,0),645668616),((13,0,0),669260354)]) (by decide +kernel)⟩

def op43 : Cert 6 1 :=
  ⟨⟨11,8,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((9,1,1),946980637),((10,0,1),2107031917),((10,1,0),284094191),((11,0,0),1646454971)]) (by decide +kernel)⟩

def op44 : Cert 6 1 :=
  ⟨⟨13,10,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 615537414 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1420470955 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,3,0),615537414),((11,2,0),645668616),((12,0,0),53805718),((12,1,0),1123463392),((13,0,0),696328769)]) (by decide +kernel)⟩

def op45 : Cert 6 1 :=
  ⟨⟨7,4,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 355117739 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,3,0),355117739),((5,2,0),1704565146),((6,0,0),1775588694),((6,1,0),1917635790),((7,0,0),1298716302)]) (by decide +kernel)⟩

def op46 : Cert 6 1 :=
  ⟨⟨7,6,4,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1065353216 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,5,0),639211930),((3,4,0),1420470955),((4,1,2),2130706432),((4,2,0),1065353216),((4,2,1),2),((4,3,0),1775588694),((5,0,1),1278423859),((5,0,2),426141288),((5,1,0),1278423861),((5,1,1),2130706431),((6,0,0),1491494503),((6,1,0),355117739),((7,0,0),649358151)]) (by decide +kernel)⟩

def op47 : Cert 6 2 :=
  ⟨⟨2,2,99,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((0,0,0),1),((0,0,1),2130706431),((0,0,2),1)]) (by decide +kernel)⟩

def op48 : Cert 6 2 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,0,3),2130706432),((0,1,2),3),((0,2,1),2130706430),((0,3,0),1)]) (by decide +kernel)⟩

def op49 : Cert 6 2 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,1,1),2130706432),((0,1,2),1),((0,2,0),1),((0,2,1),2130706432),((1,0,0),1),((1,0,1),2130706432),((1,1,0),2130706432),((1,1,1),1)]) (by decide +kernel)⟩

def op50 : Cert 6 2 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 3 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,3,0),1),((0,3,1),2130706432),((1,1,1),2130706430),((1,1,2),3),((2,0,0),3),((2,0,1),2130706430),((3,0,0),2130706432),((3,0,1),1)]) (by decide +kernel)⟩

def op51 : Cert 6 2 :=
  ⟨⟨6,5,6,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 15 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706413 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706313 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 90 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 60 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706403 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((1,5,0),2130706427),((2,3,1),2130706373),((2,4,0),75),((3,1,2),2130706373),((3,2,0),2130706373),((3,2,1),300),((3,3,0),2130706233),((4,0,1),2130706403),((4,0,2),75),((4,1,0),120),((4,1,1),2130706133),((4,2,0),150),((5,0,0),2130706397),((5,0,1),60),((5,1,0),2130706403),((6,0,0),1)]) (by decide +kernel)⟩

def op52 : Cert 6 2 :=
  ⟨⟨5,4,6,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706431 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 12 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706427 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706429 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,5,0),1278423860),((1,3,1),4),((1,4,0),2130706429),((2,1,2),6),((2,2,0),6),((2,2,1),2130706409),((2,3,0),12),((3,0,1),4),((3,0,2),2130706425),((3,1,0),2130706421),((3,1,1),24),((3,2,0),2130706425),((4,0,0),3),((4,0,1),2130706429),((4,1,0),1)]) (by decide +kernel)⟩

def op53 : Cert 6 2 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706430 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,2,2),1),((0,3,1),2130706431),((0,4,0),1),((1,0,3),2130706431),((1,1,1),2),((1,1,2),2),((1,2,0),2130706431),((2,0,0),2130706430),((2,0,1),4),((2,1,0),2),((2,1,1),2130706429),((2,2,0),1)]) (by decide +kernel)⟩

def op54 : Cert 6 2 :=
  ⟨⟨7,6,6,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 3 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706428 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706403 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 30 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 20 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706418 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,5,0),2130706430),((3,3,1),2130706413),((3,4,0),30),((4,1,2),2130706418),((4,2,0),2130706418),((4,2,1),90),((4,3,0),2130706358),((5,0,1),2130706427),((5,0,2),18),((5,1,0),30),((5,1,1),2130706343),((5,2,0),60),((6,0,0),2130706423),((6,0,1),20),((6,1,0),2130706418),((7,0,0),1217546534)]) (by decide +kernel)⟩

def op55 : Cert 6 2 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1217546533 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,2,1),2130706432),((6,3,0),710235478),((7,0,2),1217546533),((7,1,0),608773266),((7,1,1),2),((8,0,0),608773267),((8,0,1),1598029824),((8,1,0),837063241),((9,0,0),321297002)]) (by decide +kernel)⟩

def op56 : Cert 6 2 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1014622111 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353216 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,3,0),1014622111),((8,2,0),266338304),((9,0,0),820152873),((9,1,0),684869925),((10,0,0),820152873)]) (by decide +kernel)⟩

def op57 : Cert 6 2 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1674126483 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1927782011 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159901 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470954 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,2,1),608773266),((7,3,0),1927782011),((8,0,2),1674126483),((8,1,0),304386633),((8,1,1),913159901),((9,0,0),1893961274),((9,0,1),473490318),((9,1,0),1420470955),((10,0,0),388938476)]) (by decide +kernel)⟩

def op58 : Cert 6 2 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1640305746 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1471202061 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 304386634 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1014622110 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 710235476 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,2,1),1978513116),((8,3,0),1471202061),((9,0,2),1640305746),((9,1,0),169103685),((9,1,1),304386634),((10,0,0),1995423485),((10,0,1),304386633),((10,1,0),236745159),((11,0,0),1108397791)]) (by decide +kernel)⟩

def op59 : Cert 6 2 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 228289975 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1521933166 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,3,0),228289975),((9,2,0),101462211),((10,0,0),1344374297),((10,1,0),1242912086),((11,0,0),793250014)]) (by decide +kernel)⟩

def op60 : Cert 6 2 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1834774984 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 799014912 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,3,0),1834774984),((10,2,0),585944269),((11,0,0),80708577),((11,1,0),1846612242),((12,0,0),479677976)]) (by decide +kernel)⟩

def op61 : Cert 6 2 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,0,0),1116084322),((10,0,0),1572664272)]) (by decide +kernel)⟩

def op62 : Cert 6 2 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1420470955 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 4 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470952 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1420470952 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,2,1),2130706431),((5,3,0),1420470956),((6,0,2),1420470955),((6,1,0),1420470954),((6,1,1),4),((7,0,0),1116084323),((7,0,1),1521933165),((7,1,0),1014622110),((8,0,0),1268277639)]) (by decide +kernel)⟩

def op63 : Cert 6 2 :=
  ⟨⟨4,3,6,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1065353218 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706427 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353218 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,3,1),2130706432),((0,4,0),532676609),((1,1,2),2130706430),((1,2,0),2130706430),((1,2,1),9),((1,3,0),2130706430),((2,0,1),2130706430),((2,0,2),1065353221),((2,1,0),6),((2,1,1),2130706424),((2,2,0),1065353218),((3,0,0),2130706432),((3,0,1),1)]) (by decide +kernel)⟩

def op64 : Cert 6 2 :=
  ⟨⟨9,6,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1846612242 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 426141286 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,3,0),1846612242),((7,2,0),1034914553),((8,0,0),1902416458),((8,1,0),913159900),((9,0,0),1515169019)]) (by decide +kernel)⟩

def op65 : Cert 6 2 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1116084322 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 913159900 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1217546534 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 304386632 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1217546532 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,4,0),760966583),((8,2,1),1521933166),((8,3,0),1),((9,0,2),1116084322),((9,1,0),659504372),((9,1,1),1217546534),((9,2,0),304386632),((10,0,0),2029244222),((10,0,1),2069829106),((10,1,0),1988659338),((11,0,0),564960039)]) (by decide +kernel)⟩

def op66 : Cert 6 2 :=
  ⟨⟨3,2,6,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1065353216 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 355117739 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,1,2),1065353217),((0,2,0),1065353217),((0,2,1),2130706432),((0,3,0),355117739),((1,0,1),1),((1,0,2),2130706432),((1,1,0),2130706432),((1,1,1),1)]) (by decide +kernel)⟩

def op67 : Cert 6 2 :=
  ⟨⟨6,5,4,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 3 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 710235477 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706425 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1420470956 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,3,1),710235477),((3,1,2),2130706429),((3,2,0),2130706427),((3,2,1),10),((4,0,1),2130706427),((4,0,2),7),((4,1,0),11),((4,1,1),2130706423),((4,2,0),2130706431),((5,0,0),1988659336),((5,0,1),1420470956),((5,1,0),852282574)]) (by decide +kernel)⟩

def op68 : Cert 6 2 :=
  ⟨⟨12,10,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1207400312 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,0,2),1207400312),((11,0,0),1045983158),((11,0,1),1123463392),((12,0,0),965274581)]) (by decide +kernel)⟩

def op69 : Cert 6 2 :=
  ⟨⟨11,6,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,1,0),740674141),((11,0,0),631832860)]) (by decide +kernel)⟩

def op70 : Cert 6 2 :=
  ⟨⟨11,7,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,0,1),1828856355),((11,0,0),1105707505)]) (by decide +kernel)⟩

def op71 : Cert 6 2 :=
  ⟨⟨7,5,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706432 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470957 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 10 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 710235471 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706428 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,2,1),2130706428),((4,3,0),1420470957),((5,0,2),2130706432),((5,1,0),2130706429),((5,1,1),10),((6,0,0),1420470958),((6,0,1),1420470952),((6,1,0),2130706431),((7,0,0),507311056)]) (by decide +kernel)⟩

def op72 : Cert 6 2 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 852282573 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 426141287 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 426141289 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 532676606 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,4,0),799014912),((5,2,1),852282572),((5,3,0),1491494505),((6,0,2),852282573),((6,1,0),1065353216),((6,1,1),426141289),((6,2,0),532676606),((7,0,0),152193317),((7,0,1),913159899),((7,1,0),304386634),((8,0,0),315801132)]) (by decide +kernel)⟩

def op73 : Cert 6 2 :=
  ⟨⟨9,6,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,0,0),1445836508),((9,0,0),1014622111)]) (by decide +kernel)⟩

def op74 : Cert 6 2 :=
  ⟨⟨13,9,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((12,0,1),803857427),((13,0,0),1861760621)]) (by decide +kernel)⟩

def op75 : Cert 6 2 :=
  ⟨⟨8,6,2,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,1,0),852282573),((7,1,0),730527920),((8,0,0),1993732448)]) (by decide +kernel)⟩

def op76 : Cert 6 2 :=
  ⟨⟨11,8,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((9,1,1),946980637),((10,0,1),2107031917),((10,1,0),284094191),((11,0,0),1646454971)]) (by decide +kernel)⟩

def op77 : Cert 6 2 :=
  ⟨⟨10,8,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 722918254 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,0,2),722918254),((9,0,0),1902416458),((9,0,1),1242912086),((10,0,0),1344374297)]) (by decide +kernel)⟩

def op78 : Cert 6 2 :=
  ⟨⟨12,9,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,1,1),639211930),((11,0,1),2053226199),((11,1,0),1530234620),((12,0,0),1646454971)]) (by decide +kernel)⟩

def op79 : Cert 6 2 :=
  ⟨⟨10,7,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,1,1),1864368129),((9,0,1),887794347),((9,1,0),1805181839),((10,0,0),1231074828)]) (by decide +kernel)⟩

def op80 : Cert 6 2 :=
  ⟨⟨13,10,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 615537414 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1420470955 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,3,0),615537414),((11,2,0),645668616),((12,0,0),53805718),((12,1,0),1123463392),((13,0,0),696328769)]) (by decide +kernel)⟩

def op81 : Cert 6 2 :=
  ⟨⟨7,6,4,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 426141287 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1065353216 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706431 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,5,0),639211930),((3,4,0),1420470955),((4,1,2),2130706432),((4,2,0),1065353216),((4,2,1),2),((4,3,0),1775588694),((5,0,1),1278423859),((5,0,2),426141288),((5,1,0),1278423861),((5,1,1),2130706431),((6,0,0),1491494503),((6,1,0),355117739),((7,0,0),649358151)]) (by decide +kernel)⟩

def op82 : Cert 6 2 :=
  ⟨⟨6,5,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706429 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 4 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,1,2),2),((4,0,1),6),((4,0,2),2130706429),((4,1,0),2),((4,1,1),2130706429),((5,0,0),2130706430),((5,0,1),426141289),((5,1,0),1704565147)]) (by decide +kernel)⟩

def op83 : Cert 6 2 :=
  ⟨⟨12,7,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((11,1,0),1246140429),((12,0,0),442283002)]) (by decide +kernel)⟩

def op84 : Cert 6 2 :=
  ⟨⟨12,8,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((11,0,1),361574425),((12,0,0),884566004)]) (by decide +kernel)⟩

def op85 : Cert 6 2 :=
  ⟨⟨10,5,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,1,0),524221424),((10,0,0),216452717)]) (by decide +kernel)⟩

def op86 : Cert 6 2 :=
  ⟨⟨10,6,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((9,0,1),786332136),((10,0,0),1390032292)]) (by decide +kernel)⟩

def op87 : Cert 6 2 :=
  ⟨⟨8,7,4,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1704565147 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 852282573 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1704565144 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,3,1),1420470955),((5,1,2),852282572),((5,2,0),1278423858),((5,2,1),426141290),((5,3,0),1562518051),((6,0,1),852282572),((6,0,2),852282575),((6,1,0),426141290),((6,1,1),1704565143),((6,2,0),2130706432),((7,0,0),162339537),((7,0,1),710235478),((7,1,0),1521933167),((8,0,0),558042161)]) (by decide +kernel)⟩

def op88 : Cert 6 2 :=
  ⟨⟨13,10,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((11,1,1),1162203509),((12,0,1),726377193),((12,1,0),645668616),((13,0,0),669260354)]) (by decide +kernel)⟩

def op89 : Cert 6 2 :=
  ⟨⟨8,5,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 639211930 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1598029824 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,3,0),639211930),((6,2,0),532676608),((7,0,0),1674126483),((7,1,0),1278423860),((8,0,0),1449641341)]) (by decide +kernel)⟩

def op90 : Cert 6 2 :=
  ⟨⟨8,7,4,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 3 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706431 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706421 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,1,2),2130706427),((5,2,0),2130706427),((5,2,1),12),((5,3,0),2130706431),((6,0,1),2130706427),((6,0,2),9),((6,1,0),12),((6,1,1),2130706421),((7,0,0),1826319798),((8,0,0),152193317)]) (by decide +kernel)⟩

def op91 : Cert 7 1 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,0,2),2130706432),((0,0,3),1),((0,1,0),2),((0,1,1),2130706431),((0,2,0),2130706432),((0,2,1),1)]) (by decide +kernel)⟩

def op92 : Cert 7 1 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,1,3),1),((0,2,2),2130706430),((0,3,1),3),((0,4,0),2130706432),((1,0,2),2130706430),((1,0,3),2),((1,1,0),3),((1,2,0),2130706430),((1,3,0),1)]) (by decide +kernel)⟩

def op93 : Cert 7 1 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,2,1),1),((0,2,2),2130706432),((0,3,0),2130706432),((0,3,1),1),((1,0,2),2130706431),((1,0,3),2),((1,1,0),2),((1,1,1),2130706431),((2,0,0),1),((2,0,1),2130706432),((2,1,0),2130706432),((2,1,1),1)]) (by decide +kernel)⟩

def op94 : Cert 7 1 :=
  ⟨⟨5,4,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 6 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706429 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706421 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,4,1),1),((0,5,0),1278423859),((1,2,2),6),((1,3,0),4),((1,3,1),2130706417),((1,4,0),6),((2,0,3),2),((2,1,1),12),((2,1,2),2130706409),((2,2,0),2130706415),((2,2,1),36),((2,3,0),2130706425),((3,0,0),2130706423),((3,0,1),12),((3,1,0),12),((3,1,1),2130706417),((3,2,0),2),((4,0,0),2130706432),((4,0,1),1)]) (by decide +kernel)⟩

def op95 : Cert 7 1 :=
  ⟨⟨6,5,6,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1065353244 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706418 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706388 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353219 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1598029826 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,6,0),1775588694),((1,4,1),1598029826),((2,2,2),1065353239),((2,3,0),15),((2,3,1),2130706383),((2,4,0),1065353229),((3,0,3),355117748),((3,1,1),55),((3,1,2),2130706333),((3,2,0),1065353144),((3,2,1),125),((3,3,0),710235461),((4,0,0),2130706393),((4,0,1),45),((4,1,0),45),((4,1,1),2130706383),((5,0,0),532676606),((5,0,1),1598029826),((5,1,0),1)]) (by decide +kernel)⟩

def op96 : Cert 7 1 :=
  ⟨⟨7,6,5,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 315 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706293 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706013 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,2,2),210),((3,3,0),140),((3,3,1),2130706013),((3,4,0),105),((4,0,3),105),((4,1,1),630),((4,1,2),2130705383),((4,2,0),2130705698),((4,2,1),1155),((4,3,0),2130706293),((5,0,0),2130706034),((5,0,1),420),((5,1,0),420),((5,1,1),2130706013),((6,0,0),2130706426),((7,0,0),1)]) (by decide +kernel)⟩

def op97 : Cert 7 1 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 887794347 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 532676609 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,2,1),887794347),((10,0,2),603700156),((10,1,0),887794347),((10,1,1),958817895),((10,2,0),1846612242),((11,0,0),1646454971),((11,0,1),1730391891),((11,1,0),1530234620),((12,0,0),944290351)]) (by decide +kernel)⟩

def op98 : Cert 7 1 :=
  ⟨⟨5,5,6,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 14 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470958 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 14 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,3,2),1420470956),((0,4,0),1775588695),((0,4,1),1420470954),((1,1,3),2130706427),((1,2,1),2130706421),((1,2,2),15),((2,0,2),2130706388),((2,0,3),1420470996),((2,1,0),42),((2,1,1),2130706401),((2,2,0),2130706426),((2,3,0),710235479),((3,0,0),710235494),((3,0,1),1420470940),((3,1,0),1420470938),((3,1,1),710235493),((3,2,0),1)]) (by decide +kernel)⟩

def op99 : Cert 7 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 304386633 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,1,2),1826319800),((7,2,0),1826319800),((7,2,1),304386633),((8,0,1),1065353217),((8,0,2),1293643191),((8,1,0),1978513116),((9,0,0),1217546533),((9,0,1),355117739),((9,1,0),1471202061),((10,0,0),558042161)]) (by decide +kernel)⟩

def op100 : Cert 7 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,0,1),532676609),((8,0,2),799014912),((9,0,0),1420470955),((10,0,0),1242912086)]) (by decide +kernel)⟩

def op101 : Cert 7 1 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,0,2),603700156),((11,0,0),522991579),((11,0,1),1446297700),((12,0,0),1105707505)]) (by decide +kernel)⟩

def op102 : Cert 7 1 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1183725796 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 355117739 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,4,0),1509250390),((9,2,1),1183725796),((9,3,0),355117739),((10,0,2),1515169019),((10,1,0),591862898),((10,1,1),1278423860),((10,2,0),2083357401),((11,0,0),92545835),((11,0,1),176482755),((11,1,0),1754066407),((12,0,0),1078804646)]) (by decide +kernel)⟩

def op103 : Cert 7 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 507311055 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 236745159 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1420470956 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 710235479 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((6,3,1),1893961274),((7,1,2),1623395378),((7,2,0),1420470956),((7,2,1),1217546532),((7,3,0),236745159),((8,0,1),507311056),((8,0,2),938525452),((8,1,0),1014622110),((8,1,1),1420470956),((8,2,0),1065353217),((9,0,0),1003348532),((9,0,1),2051791380),((9,1,0),169103685),((10,0,0),1595211430)]) (by decide +kernel)⟩

def op104 : Cert 7 1 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1826319800 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 710235477 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706432 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,3,1),1420470955),((6,4,0),1598029825),((7,1,2),304386633),((7,2,0),1217546533),((7,2,1),1826319801),((7,3,0),710235477),((8,0,1),1902416458),((8,0,2),1598029825),((8,1,0),1598029825),((8,1,1),2130706432),((8,2,0),1331691521),((9,0,0),1412015771),((9,0,1),651049188),((10,0,0),1475429653)]) (by decide +kernel)⟩

def op105 : Cert 7 1 :=
  ⟨⟨13,8,1,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((11,2,0),361574425),((12,1,0),1353751865),((13,0,0),534911615)]) (by decide +kernel)⟩

def op106 : Cert 7 1 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((9,0,2),558042161),((10,0,0),2039390443),((10,0,1),923306121),((11,0,0),1263665720)]) (by decide +kernel)⟩

def op107 : Cert 7 1 :=
  ⟨⟨13,9,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((11,1,1),1084723275),((12,0,1),1407557583),((12,1,0),965274581),((13,0,0),1072803239)]) (by decide +kernel)⟩

def op108 : Cert 7 1 :=
  ⟨⟨14,10,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((12,1,1),1969289279),((13,0,1),1586854791),((13,1,0),1410537592),((14,0,0),95608622)]) (by decide +kernel)⟩

def op109 : Cert 7 1 :=
  ⟨⟨9,8,3,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((6,0,3),1562518051),((7,0,0),791405247),((7,0,1),608773266),((8,0,0),1034914553),((8,0,1),1369739850),((9,0,0),432905434)]) (by decide +kernel)⟩

def op110 : Cert 7 2 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((0,1,0),2130706432),((0,1,1),2),((0,1,2),2130706432),((1,0,0),1),((1,0,1),2130706431),((1,0,2),1)]) (by decide +kernel)⟩

def op111 : Cert 7 2 :=
  ⟨⟨3,3,99,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,0,2),2130706432),((0,0,3),1),((0,1,1),2),((0,1,2),2130706431),((0,2,0),2130706432),((0,2,1),1)]) (by decide +kernel)⟩

def op112 : Cert 7 2 :=
  ⟨⟨5,4,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 6 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 6 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706429 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706421 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,4,1),1),((0,5,0),1278423859),((1,2,2),6),((1,3,0),4),((1,3,1),2130706417),((1,4,0),6),((2,0,3),2),((2,1,1),12),((2,1,2),2130706409),((2,2,0),2130706415),((2,2,1),36),((2,3,0),2130706425),((3,0,0),2),((3,0,1),2130706421),((3,0,2),12),((3,1,0),12),((3,1,1),2130706417),((3,2,0),2),((4,0,0),2130706432),((4,0,1),1)]) (by decide +kernel)⟩

def op113 : Cert 7 2 :=
  ⟨⟨4,3,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706432 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 710235478 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((0,2,2),1065353216),((0,3,0),1420470955),((0,3,1),1),((0,4,0),532676608),((1,0,3),1420470955),((1,1,1),2130706431),((1,1,2),3),((1,2,0),2),((1,2,1),2130706430),((1,3,0),710235478),((2,0,0),1065353216),((2,0,1),2),((2,0,2),1065353215),((2,1,0),2130706432),((2,1,1),1)]) (by decide +kernel)⟩

def op114 : Cert 7 2 :=
  ⟨⟨6,5,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2130706423 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706423 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 10 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 30 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706423 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706428 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,6,0),1775588694),((1,4,1),2130706428),((1,5,0),5),((2,2,2),2130706418),((2,3,0),2130706423),((2,3,1),50),((2,4,0),2130706408),((3,0,3),1420470952),((3,1,1),2130706413),((3,1,2),50),((3,2,0),40),((3,2,1),2130706333),((3,3,0),710235511),((4,0,0),1065353214),((4,0,1),20),((4,0,2),2130706408),((4,1,0),2130706403),((4,1,1),50),((4,2,0),1065353204),((5,0,0),4),((5,0,1),2130706428),((5,1,0),1)]) (by decide +kernel)⟩

def op115 : Cert 7 2 :=
  ⟨⟨4,4,99,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706430 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,1,3),1),((0,2,2),2130706430),((0,3,1),3),((0,4,0),2130706432),((1,0,2),2130706430),((1,0,3),2),((1,1,0),3),((1,2,0),2130706430),((1,3,0),1),((2,0,0),2130706430),((2,0,1),6),((2,0,2),2130706430)]) (by decide +kernel)⟩

def op116 : Cert 7 2 :=
  ⟨⟨9,7,4,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 7 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 7 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706419 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706391 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 35 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1065353234 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706419 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,5,0),1065353213),((5,3,1),2130706419),((5,4,0),1065353241),((6,1,2),2130706426),((6,2,0),2130706426),((6,2,1),49),((6,3,0),2130706384),((7,0,1),2130706431),((7,0,2),7),((7,1,0),12),((7,1,1),2130706391),((7,2,0),35),((8,0,0),1598029821),((8,0,1),532676617),((8,1,0),1598029816),((9,0,0),177558870)]) (by decide +kernel)⟩

def op117 : Cert 7 2 :=
  ⟨⟨7,6,5,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1598029836 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 532676622 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1065353199 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1598029821 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 799014913 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,4,1),799014913),((3,2,2),532676617),((3,3,0),355117748),((3,3,1),2130706413),((3,4,0),1242912088),((4,0,3),532676612),((4,1,1),1065353244),((4,1,2),1065353174),((4,2,0),1598029786),((4,2,1),50),((5,0,0),1598029830),((5,0,1),1065353189),((5,0,2),1065353239),((5,1,0),1065353240),((5,1,1),2130706413),((5,2,0),1598029821),((6,0,0),1686809258),((6,0,1),799014913),((6,1,0),1775588695)]) (by decide +kernel)⟩

def op118 : Cert 7 2 :=
  ⟨⟨7,6,6,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2130706118 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706118 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 280 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 840 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706223 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706328 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((2,4,1),2130706328),((2,5,0),84),((3,2,2),2130706013),((3,3,0),2130706153),((3,3,1),1260),((3,4,0),2130705908),((4,0,3),2130706328),((4,1,1),2130705803),((4,1,2),1470),((4,2,0),1155),((4,2,1),2130703808),((4,3,0),700),((5,0,0),2130706349),((5,0,1),630),((5,0,2),2130705698),((5,1,0),2130705593),((5,1,1),1260),((5,2,0),2130706223),((6,0,0),98),((6,0,1),2130706328),((7,0,0),1)]) (by decide +kernel)⟩

def op119 : Cert 7 2 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 684869925 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 913159899 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((8,2,1),684869925),((9,1,0),1471202061),((9,1,1),202924422),((9,2,0),887794347),((10,0,0),238436196),((10,0,1),1242912086),((10,1,0),456579950),((11,0,0),161417154)]) (by decide +kernel)⟩

def op120 : Cert 7 2 :=
  ⟨⟨10,8,4,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 3 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706426 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706412 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 21 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1065353227 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1065353206 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,5,0),1491494501),((6,3,1),2130706426),((6,4,0),14),((7,1,2),2130706430),((7,2,0),2130706430),((7,2,1),24),((7,3,0),2130706405),((8,0,1),1598029824),((8,0,2),3),((8,1,0),1598029830),((8,1,1),2130706412),((8,2,0),21),((9,0,0),1598029823),((9,0,1),1420470960),((9,1,0),355117733),((10,0,0),142047096)]) (by decide +kernel)⟩

def op121 : Cert 7 2 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1194132177 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1194132177 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1693638447 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1311203958 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 491701483 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1966805938 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,3,1),437067986),((7,1,2),936574256),((7,2,0),1006817325),((7,2,1),2013634652),((7,3,0),1693638447),((8,0,1),1791198265),((8,0,2),1194132177),((8,1,0),1627297771),((8,1,1),1311203958),((8,2,0),2048756185),((9,0,0),1534941142),((9,0,1),1921278023),((9,1,0),1767783909),((10,0,0),1831522990)]) (by decide +kernel)⟩

def op122 : Cert 7 2 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1242912086 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1598029824 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((9,2,1),1242912086),((10,1,0),1242912086),((10,1,1),1171888538),((10,2,0),284094191),((11,0,0),1007243041),((11,0,1),1846612242),((11,1,0),600471813),((12,0,0),161417154)]) (by decide +kernel)⟩

def op123 : Cert 7 2 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 426141288 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 426141288 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1065353213 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1278423857 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,1,2),1704565145),((6,2,0),1704565145),((6,2,1),426141288),((7,0,1),1278423859),((7,0,2),426141288),((7,1,0),1704565148),((8,0,0),319605965),((8,0,1),1598029824),((8,1,0),1065353216),((9,0,0),71023548)]) (by decide +kernel)⟩

def op124 : Cert 7 2 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1917635790 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1917635790 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1704565145 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2045478174 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,1,2),213070643),((8,2,0),213070643),((8,2,1),1917635790),((9,0,1),568188382),((9,0,2),1917635790),((9,1,0),426141287),((10,0,0),1875021661),((10,0,1),1647746308),((10,1,0),1235809731),((11,0,0),1685195088)]) (by decide +kernel)⟩

def op125 : Cert 7 2 :=
  ⟨⟨3,2,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((0,0,3),710235478),((0,1,1),2),((0,1,2),2130706431),((0,2,0),2130706432),((0,2,1),1),((1,0,0),1),((1,0,1),2130706431),((1,0,2),1)]) (by decide +kernel)⟩

def op126 : Cert 7 2 :=
  ⟨⟨8,7,5,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1065353221 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1065353222 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 532676607 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1598029816 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1065353214 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1953147564 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,4,1),1953147564),((4,2,2),1331691525),((4,3,0),177558874),((4,3,1),177558859),((4,4,0),133169153),((5,0,3),1065353218),((5,1,1),11),((5,1,2),1598029806),((5,2,0),532676590),((5,2,1),1065353241),((5,3,0),1953147564),((6,0,0),532676610),((6,0,1),2130706422),((6,0,2),266338314),((6,1,0),1242912098),((6,1,1),177558859),((6,2,0),1065353214),((7,0,0),1674126482),((7,0,1),1953147564),((7,1,0),304386634),((8,0,0),1639248848)]) (by decide +kernel)⟩

def op127 : Cert 7 2 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 913159900 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706432 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((7,2,1),913159900),((8,1,0),1141449875),((8,1,1),532676608),((8,2,0),1445836508),((9,0,0),1707947220),((9,0,1),684869925),((9,1,0),980801374),((10,0,0),2039390443)]) (by decide +kernel)⟩

def op128 : Cert 7 2 :=
  ⟨⟨6,5,5,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2130706429 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 2130706428 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 3 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,6,0),603700156),((2,2,2),1065353215),((2,3,0),2130706431),((2,3,1),3),((3,0,3),1420470954),((3,1,1),2130706423),((3,1,2),12),((3,2,0),10),((3,2,1),2130706423),((3,3,0),710235477),((4,0,0),1598029822),((4,0,1),10),((4,0,2),1065353210),((4,1,0),1065353212),((4,1,1),3),((4,2,0),532676609)]) (by decide +kernel)⟩

def op129 : Cert 7 2 :=
  ⟨⟨11,8,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1217546533 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,4,0),228289975),((8,3,0),1217546533),((9,1,0),329752186),((9,2,0),976573782),((10,0,0),182631980),((10,1,0),101462211),((11,0,0),944290351)]) (by decide +kernel)⟩

def op130 : Cert 7 2 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 266338304 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,4,0),2064121857),((9,3,0),266338304),((10,1,0),1509250390),((10,2,0),1882124016),((11,0,0),2109722203),((11,1,0),747361423),((12,0,0),1200540083)]) (by decide +kernel)⟩

def op131 : Cert 7 2 :=
  ⟨⟨8,6,4,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 21 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 21 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 2130706398 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706328 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 70 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 35 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 2130706412 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((3,5,0),2130706426),((4,3,1),2130706398),((4,4,0),1065353269),((5,1,2),2130706412),((5,2,0),2130706412),((5,2,1),126),((5,3,0),2130706328),((6,0,1),2130706426),((6,0,2),21),((6,1,0),35),((6,1,1),2130706328),((6,2,0),70),((7,0,0),2130706423),((7,0,1),20),((7,1,0),2130706418),((8,0,0),532676609)]) (by decide +kernel)⟩

def op132 : Cert 7 2 :=
  ⟨⟨5,4,5,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 12 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 9 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 6 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,5,0),1491494503),((1,2,2),2130706430),((1,3,0),2130706429),((1,3,1),6),((2,0,3),4),((2,1,1),18),((2,1,2),2130706418),((2,3,0),2130706432),((3,0,0),13),((3,0,1),2130706415),((3,0,2),6),((3,1,0),2130706425),((3,1,1),6),((3,2,0),1)]) (by decide +kernel)⟩

def op133 : Cert 7 2 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 983402970 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 983402970 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1038036468 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1147303462 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 109266994 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 437067986 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((4,3,1),1092669965),((5,1,2),1147303463),((5,2,0),327800988),((5,2,1),1966805941),((5,3,0),1038036468),((6,0,1),1256570460),((6,0,2),983402970),((6,1,0),710235480),((6,1,1),1147303462),((6,2,0),54633497),((7,0,0),1506323595),((7,0,1),1030231682),((7,1,0),1756076731),((8,0,0),1594127432)]) (by decide +kernel)⟩

def op134 : Cert 7 2 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1775588694 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((6,4,0),621456043),((7,3,0),1775588694),((8,1,0),494628279),((8,2,0),1008280723),((9,0,0),359345331),((9,1,0),1970057932),((10,0,0),1068312531)]) (by decide +kernel)⟩

def op135 : Cert 7 2 :=
  ⟨⟨13,10,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1846612242 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 710235477 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,2,1),1846612242),((11,1,0),1485037817),((11,1,1),1291337232),((11,2,0),1007243041),((12,0,0),15065601),((12,0,1),1123463392),((12,1,0),1954223678),((13,0,0),517031561)]) (by decide +kernel)⟩

def op136 : Cert 7 2 :=
  ⟨⟨12,9,2,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,1,0),558042161),((11,0,0),235207853),((11,1,0),1969289279),((12,0,0),1579582150)]) (by decide +kernel)⟩

def op137 : Cert 7 2 :=
  ⟨⟨13,8,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((12,0,1),830760286),((13,0,0),1419477619)]) (by decide +kernel)⟩

def op138 : Cert 7 2 :=
  ⟨⟨13,10,2,fun e => ((if e.2.1 = 3 ∧ e.2.2 = 0 then 1183725796 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((9,4,0),1834774984),((10,3,0),1183725796),((11,1,0),322834308),((11,2,0),1239683743),((12,0,0),669343132),((12,1,0),1330077349),((13,0,0),1404494796)]) (by decide +kernel)⟩

def op139 : Cert 7 2 :=
  ⟨⟨9,7,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 491701485 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 491701485 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1475104454 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1966805937 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1147303462 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1393154206 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,3,1),655601979),((6,1,2),1639004948),((6,2,0),163900494),((6,2,1),655601981),((6,3,0),1475104454),((7,0,1),1451690097),((7,0,2),491701485),((7,1,0),561944555),((7,1,1),1966805937),((7,2,0),796088117),((8,0,0),1112181929),((8,0,1),1434129330),((8,1,0),1475104454),((9,0,0),558042161)]) (by decide +kernel)⟩

def op140 : Cert 7 2 :=
  ⟨⟨12,9,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((10,0,2),639211930),((11,0,1),929762807),((12,0,0),1727163548)]) (by decide +kernel)⟩

def op141 : Cert 7 2 :=
  ⟨⟨11,8,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((9,0,2),946980637),((10,0,1),568188382),((11,0,0),38740117)]) (by decide +kernel)⟩

def op142 : Cert 7 2 :=
  ⟨⟨5,5,7,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 2130706420 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 26 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 1420470955 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 2130706420 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((0,3,2),1420470956),((0,4,0),1775588695),((0,4,1),1420470954),((1,1,3),3),((1,2,1),2130706430),((1,2,2),2130706430),((1,3,0),3),((2,0,2),18),((2,0,3),1420470936),((2,1,0),2130706412),((2,1,1),22),((2,2,0),2),((2,3,0),710235476),((3,0,0),1420470978),((3,0,1),2130706378),((3,0,2),710235511),((3,1,0),1420470965),((3,1,1),710235466),((3,2,0),1)]) (by decide +kernel)⟩

def op143 : Cert 7 2 :=
  ⟨⟨9,6,2,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1278423860 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 852282572 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 2130706432 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((6,2,1),1278423860),((7,1,0),1826319800),((7,1,1),2069829106),((7,2,0),1217546533),((8,0,0),1171888538),((8,0,1),913159900),((8,1,0),547895940),((9,0,0),1344374297)]) (by decide +kernel)⟩

def op144 : Cert 7 2 :=
  ⟨⟨10,8,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1704565147 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1704565147 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 1491494501 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1491494501 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,1,2),426141286),((7,2,0),426141286),((7,2,1),1704565147),((8,0,1),213070643),((8,0,2),1704565147),((8,1,0),532676609),((9,0,0),1207400312),((9,0,1),2024171111),((9,1,0),532676608),((10,0,0),1562518051)]) (by decide +kernel)⟩

def op145 : Cert 7 2 :=
  ⟨⟨8,6,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1278423864 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1278423864 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 2130706426 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 852282569 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((5,1,2),852282569),((5,2,0),852282569),((5,2,1),1278423864),((6,0,1),1278423857),((6,0,2),1278423864),((6,1,0),1278423864),((7,0,0),1704565147),((7,0,1),2130706431),((7,1,0),852282572),((8,0,0),745747252)]) (by decide +kernel)⟩

def op146 : Cert 7 2 :=
  ⟨⟨11,7,2,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((10,0,0),1207400312),((11,0,0),1969289279)]) (by decide +kernel)⟩

def op147 : Cert 7 2 :=
  ⟨⟨11,9,3,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 1 then 1545347523 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 2 then 1545347523 else 0) + (if e.2.1 = 3 ∧ e.2.2 = 0 then 296581848 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 1 then 1240960889 else 0) + (if e.2.1 = 2 ∧ e.2.2 = 0 then 54633497 else 0) + (if e.2.1 = 0 ∧ e.2.2 = 1 then 218533993 else 0) + (if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((7,3,1),1834124585),((8,1,2),585358910),((8,2,0),362922524),((8,2,1),304386634),((8,3,0),296581848),((9,0,1),758364988),((9,0,2),1545347523),((9,1,0),349914549),((9,1,1),1240960889),((9,2,0),1438682121),((10,0,0),443571974),((10,0,1),1730060779),((10,1,0),1502421203),((11,0,0),1273126066)]) (by decide +kernel)⟩

def op148 : Cert 7 2 :=
  ⟨⟨13,8,1,fun e => ((if e.2.1 = 2 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((11,2,0),361574425),((12,1,0),1353751865),((13,0,0),534911615)]) (by decide +kernel)⟩

def op149 : Cert 7 2 :=
  ⟨⟨13,10,1,fun e => ((if e.2.1 = 0 ∧ e.2.2 = 2 then 1 else 0))⟩,
   tested (R:=[((11,0,2),1162203509),((12,0,1),1291337232),((13,0,0),573651732)]) (by decide +kernel)⟩

def op150 : Cert 7 2 :=
  ⟨⟨13,9,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((11,1,1),1084723275),((12,0,1),1407557583),((12,1,0),965274581),((13,0,0),1072803239)]) (by decide +kernel)⟩

def op151 : Cert 7 2 :=
  ⟨⟨10,7,2,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 0 then 1 else 0))⟩,
   tested (R:=[((8,1,0),1674126483),((9,0,0),524221424),((9,1,0),490400687),((10,0,0),649358151)]) (by decide +kernel)⟩

def op152 : Cert 7 2 :=
  ⟨⟨12,8,1,fun e => ((if e.2.1 = 1 ∧ e.2.2 = 1 then 1 else 0))⟩,
   tested (R:=[((10,1,1),615537414),((11,0,1),576797297),((11,1,0),1407557583),((12,0,0),2049997856)]) (by decide +kernel)⟩

/- Rank certificates at the indicated degree, support cap and price. -/
theorem rank0 : Rank 6 1 7 3 3 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank1 : Rank 6 1 7 4 4 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op29,1),(op1,2130706425),(op0,710235477)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1),(op29,1065353215),(op1,18),(op0,2)] else []) (by decide +kernel)

theorem rank2 : Rank 6 1 7 5 5 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op29,2130706430),(op19,3),(op13,12)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,2130706432),(op29,1065353217),(op19,1065353216)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op19,2),(op29,2130706432)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1),(op19,2130706430),(op13,6),(op29,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op13,12)] else []) (by decide +kernel)

theorem rank3 : Rank 6 1 7 6 6 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op29,2130706430),(op19,3),(op13,12)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,2130706432),(op29,1065353217),(op19,1065353216)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op19,2),(op29,2130706432)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1),(op19,2130706430),(op13,6),(op29,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op13,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op30,1),(op5,10),(op10,60),(op19,2130706373),(op13,200),(op29,30)] else []) (by decide +kernel)

theorem rank4 : Rank 6 1 7 7 6 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op45,6),(op22,2130706431),(op30,852282574),(op11,1278423859),(op31,710235483),(op13,2130706417)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,1420470959),(op45,2130706432),(op22,710235478),(op30,568188382),(op11,1562518051),(op31,946980636)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op31,1893961272),(op30,284094191),(op11,1846612242),(op22,1420470955),(op13,710235481)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op31,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op30,852282573),(op11,1278423860),(op31,710235475),(op13,6)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op11,2),(op30,2130706432),(op31,710235471),(op13,20)] else []) (by decide +kernel)

theorem rank5 : Rank 6 1 7 8 6 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op31,1420470957),(op17,1598029823),(op11,2),(op16,10),(op22,1065353214),(op30,532676608)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op30,941062008),(op11,781259025),(op16,710235476),(op17,408385400),(op22,1953147564),(op31,1538843535)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op22,1420470955),(op17,355117739),(op11,1136376764),(op31,710235477),(op30,639211930)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op31,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op17,1917635790),(op11,1704565146),(op31,710235477),(op30,639211930)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op17,1)] else []) (by decide +kernel)

theorem rank6 : Rank 6 1 7 9 5 1360990 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op36,15),(op7,2130706358),(op16,60)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op40,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op16,1420470962),(op7,2130706423),(op36,710235481)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op37,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op36,1)] else []) (by decide +kernel)

theorem rank7 : Rank 6 1 8 3 3 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank8 : Rank 6 1 8 4 4 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank9 : Rank 6 1 8 5 5 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op19,1),(op1,2130706429),(op0,1420470955)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1),(op19,1065353215),(op1,12),(op0,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op1,12),(op0,2)] else []) (by decide +kernel)

theorem rank10 : Rank 6 1 8 6 6 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op19,2130706424),(op15,2130706430),(op5,3),(op10,14),(op13,60)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,2130706424),(op19,1065353218),(op15,1065353217),(op5,1065353216),(op10,1420470953)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op15,2130706432),(op5,1),(op10,1420470960),(op13,16),(op19,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,2130706427),(op15,1065353218),(op5,1065353215),(op13,2130706415),(op19,3)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op13,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op10,60),(op13,120)] else []) (by decide +kernel)

theorem rank11 : Rank 6 1 8 7 6 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op22,3),(op5,2130706430),(op10,2130706429),(op19,2130706430),(op13,12)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,2130706432),(op22,1065353216),(op5,1065353217),(op10,1420470956),(op19,1065353217)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op22,1),(op5,2130706432),(op10,1420470954)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,3),(op13,6),(op22,1065353215),(op5,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op13,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op11,1),(op5,15),(op10,40),(op13,90),(op22,2130706423)] else []) (by decide +kernel)

theorem rank12 : Rank 6 1 8 8 6 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op22,1065353214),(op12,3),(op11,1065353216),(op16,10),(op17,1065353214),(op13,3)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op13,1065353217),(op22,1953147564),(op12,1065353216),(op11,1242912086),(op16,710235476),(op17,1953147564)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op17,142047096),(op11,1136376765),(op12,852282572),(op13,852282572),(op22,1420470955)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op12,1491494504),(op11,426141286),(op17,213070643),(op13,426141289)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op17,1704565147),(op11,1704565147),(op12,852282572),(op13,852282572)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op17,1)] else []) (by decide +kernel)

theorem rank13 : Rank 6 1 8 9 3 1539314 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op7,15)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op11,639211930),(op7,1065353214)] else []) (by decide +kernel)

theorem rank14 : Rank 6 1 8 9 6 1497092 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op22,1217546531),(op7,1826319789),(op11,1217546534),(op16,913159917),(op17,913159899)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op17,862428795),(op11,1268277639),(op7,1369739848),(op12,2130706432),(op16,507311055),(op22,1623395378)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op16,913159897),(op7,1826319804),(op22,507311055),(op11,1927782011),(op17,202924422)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op12,1065353215),(op11,974037227),(op7,608773258),(op16,304386639),(op17,91315991),(op22,1826319800)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op7,1826319804),(op16,913159897),(op22,1217546533),(op11,365263960),(op17,1765442473)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op17,1)] else []) (by decide +kernel)

theorem rank15 : Rank 6 1 8 11 6 1497092 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op27,21),(op7,105),(op9,2130706307)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op41,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op9,2130706419),(op7,10),(op27,4)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op28,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op27,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op18,1)] else []) (by decide +kernel)

theorem rank16 : Rank 6 1 9 3 3 1717638 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank17 : Rank 6 1 9 4 4 1717638 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank18 : Rank 6 1 9 5 5 1717638 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else []) (by decide +kernel)

theorem rank19 : Rank 6 1 9 6 4 1717638 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op15,1420470955),(op4,102589569),(op1,236745157),(op0,157830106)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op4,307768707),(op15,1065353217),(op1,710235483),(op0,473490319)] else []) (by decide +kernel)

theorem rank20 : Rank 6 1 9 6 6 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op15,1420470955),(op5,710235478),(op10,473490320),(op1,1420470958),(op0,1420470956)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1420470954),(op15,1065353217),(op5,1065353216),(op1,2)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op10,4),(op1,12),(op0,2)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op10,60),(op1,120),(op0,20)] else []) (by decide +kernel)

theorem rank21 : Rank 6 1 9 7 3 1717638 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op15,1065353218),(op4,1491494503)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op4,1828856355),(op15,532676608)] else []) (by decide +kernel)

theorem rank22 : Rank 6 1 9 7 6 1710978 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op15,1065353218),(op6,958817894),(op4,426141287),(op11,745747252),(op10,2130706428)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op10,355117739),(op6,53267661),(op4,1491494503),(op5,1065353216),(op15,532676608),(op11,585944269)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op11,639211930),(op6,1491494503),(op10,1420470954),(op5,2130706432)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op6,106535322),(op4,852282573),(op5,1065353215),(op11,1171888538),(op10,2130706432)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,2130706428),(op6,426141287),(op4,1704565146),(op10,2130706429)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2130706430),(op5,2130706403),(op6,4),(op10,2130706413)] else []) (by decide +kernel)

theorem rank23 : Rank 6 1 9 8 6 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op35,1420470965),(op5,1065353220),(op10,1065353214),(op12,745747251),(op4,1384959182),(op15,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op15,532676608),(op5,2130706432),(op10,1154132651),(op12,186436813),(op4,1944269620),(op35,1598029823)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op12,284094191),(op4,1846612242),(op10,710235477),(op35,236745161)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op10,1598029823),(op12,372873626),(op4,1757832807),(op5,1065353214),(op35,1065353213)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,2130706429),(op10,1065353213),(op12,1598029825),(op4,532676608),(op35,710235476)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1065353215),(op5,2130706413),(op10,2130706418),(op12,1065353219),(op35,710235461)] else []) (by decide +kernel)

theorem rank24 : Rank 6 1 9 9 6 1710978 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op39,2130706429),(op7,15),(op14,4),(op26,2130706428)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op35,1420470957),(op7,1065353214),(op14,1065353215),(op12,1065353217),(op26,532676607),(op39,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op26,1893961276),(op14,1893961272),(op12,710235479),(op35,236745157),(op39,1657216115)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op14,710235478),(op12,1065353216),(op26,1775588690),(op35,710235481),(op39,355117739)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op26,1420470957),(op14,1420470954),(op12,852282574),(op35,1420470954),(op39,1988659338)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op39,1)] else []) (by decide +kernel)

theorem rank25 : Rank 6 1 9 10 3 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op9,21)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op12,1598029825),(op9,1065353213)] else []) (by decide +kernel)

theorem rank26 : Rank 6 1 9 10 4 1629170 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op9,2130706307),(op7,105)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op14,1065353214),(op12,1065353218),(op9,21),(op7,1065353199)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op7,10),(op9,2130706419)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op12,1065353218),(op14,2130706430)] else []) (by decide +kernel)

theorem rank27 : Rank 6 1 9 11 6 1710978 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op27,28),(op8,2130706237),(op9,168)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op43,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op9,14),(op8,710235459),(op27,1420470960)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op28,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op27,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op18,1)] else []) (by decide +kernel)

theorem rank28 : Rank 6 1 10 3 3 1979782 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank29 : Rank 6 1 10 4 4 1979782 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank30 : Rank 6 1 10 5 4 1979782 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank31 : Rank 6 1 10 5 5 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else []) (by decide +kernel)

theorem rank32 : Rank 6 1 10 6 3 1979782 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank33 : Rank 6 1 10 6 6 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op2,60),(op3,90),(op1,2130706193),(op0,2130706213)] else []) (by decide +kernel)

theorem rank34 : Rank 6 1 10 7 6 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op2,60),(op3,90),(op1,2130706193),(op0,2130706213)] else []) (by decide +kernel)

theorem rank35 : Rank 6 1 10 8 6 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op23,710235475),(op4,1775588693),(op6,710235480),(op21,5),(op12,1065353218)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op21,355117738),(op5,1775588695),(op6,710235477),(op4,414304029),(op12,532676608),(op23,473490319)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op12,1278423860),(op4,994329669),(op5,710235479),(op6,1373121923),(op23,615537414)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op6,1988659337),(op4,1917635790),(op5,1),(op12,213070643),(op23,142047096)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,3),(op6,1988659336),(op4,852282574),(op23,1420470956)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,3),(op5,10),(op6,1420470950),(op23,710235481)] else []) (by decide +kernel)

theorem rank36 : Rank 6 1 10 9 6 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op46,2130706427),(op14,710235475),(op4,1846612241),(op5,2130706429),(op6,1704565150),(op26,710235501)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op26,1302098371),(op5,1953147565),(op6,639211929),(op4,1609867083),(op14,2012333854),(op46,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op14,1183725796),(op4,946980637),(op5,1775588695),(op26,1893961276)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op6,213070642),(op4,1029841443),(op5,1331691522),(op14,887794348),(op26,887794340)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1065353219),(op6,426141285),(op4,1704565147),(op26,2130706428),(op14,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2),(op5,1065353224),(op6,2130706427),(op26,2130706408),(op14,5)] else []) (by decide +kernel)

theorem rank37 : Rank 6 1 10 10 5 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op34,2130706426),(op9,21),(op20,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op26,887794350),(op9,1065353213),(op14,355117740),(op20,1242912083),(op34,1420470953)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op14,1420470958),(op26,1420470952),(op34,710235481),(op20,1420470952)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op14,2130706432),(op20,532676609),(op26,5),(op34,2130706427)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op14,710235479),(op26,710235476),(op34,2),(op20,2130706431)] else []) (by decide +kernel)

theorem rank38 : Rank 6 1 10 11 3 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op8,28)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op14,1065353217),(op8,710235473)] else []) (by decide +kernel)

theorem rank39 : Rank 6 1 10 11 6 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op26,1262640844),(op8,1893961252),(op18,157830102),(op14,1972876331),(op9,710235515)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op20,532676603),(op14,302507706),(op8,1341555895),(op18,1295522124),(op9,591862900),(op26,2018910109)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op9,1893961266),(op8,1736131178),(op26,1630911096),(op18,26305017),(op14,2104401416)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op18,1124539509),(op14,473490321),(op8,710235459),(op9,14),(op20,532676603),(op26,473490319)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op8,1893961280),(op9,710235473),(op26,1262640849),(op18,157830106),(op14,1972876327)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op18,1)] else []) (by decide +kernel)

theorem rank40 : Rank 6 1 10 12 3 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op8,28)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op32,1)] else []) (by decide +kernel)

theorem rank41 : Rank 6 1 10 13 3 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op8,28)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op32,1)] else []) (by decide +kernel)

theorem rank42 : Rank 6 1 11 3 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank43 : Rank 6 1 11 4 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank44 : Rank 6 1 11 5 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else []) (by decide +kernel)

theorem rank45 : Rank 6 1 11 6 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank46 : Rank 6 1 11 6 5 2105200 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op4,1207400312),(op2,2),(op3,3),(op1,2130706429),(op0,710235471)] else []) (by decide +kernel)

theorem rank47 : Rank 6 1 11 6 6 2074286 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op2,60),(op3,90),(op1,2130706193),(op0,2130706213)] else []) (by decide +kernel)

theorem rank48 : Rank 6 1 11 7 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank49 : Rank 6 1 11 7 4 2105200 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank50 : Rank 6 1 11 7 6 2074286 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1846612242),(op4,284094191),(op2,1420470958),(op3,4),(op1,2130706427),(op0,2130706424)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2130706432),(op6,2),(op2,20),(op3,30),(op1,2130706373),(op0,2130706363)] else []) (by decide +kernel)

theorem rank51 : Rank 6 1 11 8 3 2105200 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op21,5),(op4,1491494503)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op4,1828856355),(op21,355117738)] else []) (by decide +kernel)

theorem rank52 : Rank 6 1 11 8 6 2074286 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op23,1278423860),(op4,47349032),(op6,804933541),(op21,710235477),(op1,1704565148),(op0,426141287)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op21,1),(op6,710235478),(op4,568188382),(op23,852282573),(op1,1278423861)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1988659337),(op4,1278423860),(op23,994329669),(op1,1704565150),(op0,1704565147)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op6,2130706431),(op23,2),(op1,12),(op0,2)] else []) (by decide +kernel)

theorem rank53 : Rank 6 1 11 9 3 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op21,5),(op4,1491494503)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op4,1828856355),(op21,355117738)] else []) (by decide +kernel)

theorem rank54 : Rank 6 1 11 9 6 1990466 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op23,1278423860),(op4,47349032),(op6,804933541),(op21,710235477),(op1,1704565148),(op0,426141287)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op21,1),(op6,710235478),(op4,568188382),(op23,852282573),(op1,1278423861)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1988659337),(op4,1278423860),(op23,994329669),(op1,1704565150),(op0,1704565147)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op6,2130706431),(op23,2),(op1,12),(op0,2)] else []) (by decide +kernel)

theorem rank55 : Rank 6 1 11 10 5 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op23,1369739846),(op6,1116084325),(op4,1395105401),(op21,5),(op20,532676612)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op21,355117738),(op4,1010394519),(op6,1944692379),(op20,1331691520),(op23,837063242)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op20,1065353217),(op4,943598563),(op6,527603498),(op23,608773266)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op6,1765442473),(op4,502237945),(op20,1598029824),(op23,152193317)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op4,1491494503),(op6,1562518051),(op23,1420470955)] else []) (by decide +kernel)

theorem rank56 : Rank 6 1 11 11 6 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op38,852282562),(op8,28),(op24,1278423871),(op33,1420470946)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op34,1420470960),(op8,710235473),(op24,568188377),(op20,710235480),(op33,946980633),(op38,852282576)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op33,1420470960),(op24,426141281),(op20,1420470960),(op34,710235473),(op38,284094192)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op24,426141288),(op20,1598029823),(op33,1775588686),(op34,7),(op38,106535322)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op33,710235480),(op24,1278423857),(op20,2),(op34,2130706431),(op38,852282574)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op38,1)] else []) (by decide +kernel)

theorem rank57 : Rank 6 1 11 12 3 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op25,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op20,266338305),(op25,2130706427)] else []) (by decide +kernel)

theorem rank58 : Rank 6 1 11 13 3 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op25,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op42,1)] else []) (by decide +kernel)

theorem rank59 : Rank 6 1 12 3 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else []) (by decide +kernel)

theorem rank60 : Rank 6 1 12 4 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank61 : Rank 6 1 12 5 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else []) (by decide +kernel)

theorem rank62 : Rank 6 1 12 6 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op5,1),(op2,4),(op3,6),(op1,2130706421),(op0,2130706419)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,1),(op5,30),(op2,60),(op3,90),(op1,2130706193),(op0,2130706213)] else []) (by decide +kernel)

theorem rank63 : Rank 6 1 12 7 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1846612242),(op4,284094191),(op2,1420470958),(op3,4),(op1,2130706427),(op0,2130706424)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2130706432),(op6,2),(op2,20),(op3,30),(op1,2130706373),(op0,2130706363)] else []) (by decide +kernel)

theorem rank64 : Rank 6 1 12 8 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1846612242),(op4,284094191),(op2,1420470958),(op3,4),(op1,2130706427),(op0,2130706424)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2130706432),(op6,2),(op2,20),(op3,30),(op1,2130706373),(op0,2130706363)] else []) (by decide +kernel)

theorem rank65 : Rank 6 1 12 9 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank66 : Rank 6 1 12 9 6 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,1846612242),(op4,284094191),(op2,1420470958),(op3,4),(op1,2130706427),(op0,2130706424)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op4,2130706432),(op6,2),(op2,20),(op3,30),(op1,2130706373),(op0,2130706363)] else []) (by decide +kernel)

theorem rank67 : Rank 6 1 12 10 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else []) (by decide +kernel)

theorem rank68 : Rank 6 1 12 10 5 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op3,1),(op1,2),(op0,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op2,1),(op1,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op6,284094191),(op2,710235479),(op3,2),(op1,2130706431),(op0,1420470951)] else []) (by decide +kernel)

theorem rank69 : Rank 6 1 12 11 6 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op0,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op1,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op33,1420470960),(op23,94698064),(op6,118372580),(op24,1917635789),(op1,213070644),(op0,35511774)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op24,426141288),(op6,1917635789),(op23,1917635789),(op33,1775588686),(op1,852282575),(op0,1917635790)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op23,1704565146),(op6,213070643),(op24,213070644),(op33,1420470953),(op1,639211932),(op0,106535322)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op23,1420470954),(op24,1065353220),(op6,1775588693),(op33,710235466),(op1,1065353221),(op0,532676609)] else []) (by decide +kernel)

theorem rank70 : Rank 6 1 12 12 3 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op25,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op24,426141288),(op25,2130706427)] else []) (by decide +kernel)

theorem rank71 : Rank 6 1 12 13 3 2071650 :=
  ranked (W:=fun e =>
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op44,45)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op24,426141288),(op44,1065353209)] else []) (by decide +kernel)

theorem rank72 : Rank 6 2 8 2 2 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank73 : Rank 6 2 8 3 3 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank74 : Rank 6 2 8 4 4 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank75 : Rank 6 2 8 5 5 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else []) (by decide +kernel)

theorem rank76 : Rank 6 2 8 6 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op82,1065353215),(op52,1065353215),(op63,2130706431),(op67,3),(op66,24)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op66,2130706430),(op82,1598029825),(op52,1598029825),(op63,710235478),(op67,1065353216),(op47,1065353217)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op67,710235478),(op63,946980638),(op66,8),(op82,1420470955),(op47,1420470956)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op63,710235477),(op67,1065353216),(op66,2130706427),(op82,1065353217),(op47,1065353217)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op63,4),(op66,12),(op47,2)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op63,60),(op66,120),(op47,15)] else []) (by decide +kernel)

theorem rank77 : Rank 6 2 8 7 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op82,1754699416),(op52,1754699411),(op63,1462249505),(op67,376007017),(op66,1754699396),(op71,1378692398),(op51,752014035)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op52,1065353215),(op63,2130706431),(op67,3),(op66,24),(op82,1065353215)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op66,877349695),(op71,689346199),(op51,1441360234),(op52,1410026314),(op63,376007014),(op67,188003508),(op82,344673100)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op52,1880035085),(op63,501342686),(op66,1880035083),(op71,1629363743),(op51,501342690),(op82,1880035088),(op67,250671345)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op63,376007013),(op52,1942702922),(op66,877349692),(op71,689346199),(op51,1441360234),(op82,1942702925),(op67,188003508)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1378692390),(op63,793792581),(op66,1378692371),(op82,1378692399),(op67,752014034),(op71,626678363),(op51,1504028070)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,626678361),(op52,752013999),(op63,626678305),(op66,752013864),(op82,752014044),(op67,1378692389),(op71,1504028073)] else []) (by decide +kernel)

theorem rank78 : Rank 6 2 8 8 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op75,466092033),(op71,1930952705),(op62,199753728),(op63,1997537280),(op72,1331691520),(op66,1464860668)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op89,10),(op71,266338306),(op62,1864368127),(op63,1598029826),(op72,1065353214),(op66,1598029827),(op75,799014908)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op66,1531445247),(op89,710235476),(op71,565968896),(op62,1564737537),(op63,22194858),(op72,488286891),(op75,454994604)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op72,1420470955),(op71,1598029825),(op62,532676608),(op63,355117739),(op66,1917635790),(op75,532676609)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op63,1398276096),(op72,932184064),(op71,499384320),(op62,1631322113),(op66,1451543756),(op75,2030829569)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op75,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op62,133169154),(op71,1997537280),(op63,1331691520),(op72,177558869),(op66,266338303),(op75,1731198979)] else []) (by decide +kernel)

theorem rank79 : Rank 6 2 8 9 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op75,1065353214),(op71,1065353218),(op62,2130706430),(op66,2130706430),(op73,1065353218)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op73,1704565144),(op62,426141289),(op64,15),(op72,2130706429),(op75,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op66,1065353216),(op73,958817896),(op62,639211928),(op64,1065353214),(op71,532676609),(op72,1420470956),(op75,1598029824)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op72,473490318),(op62,994329669),(op73,1136376764),(op75,710235479)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op71,532676609),(op62,1278423858),(op66,213070643),(op73,319605966),(op75,532676606)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op75,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op73,1)] else []) (by decide +kernel)

theorem rank80 : Rank 6 2 8 10 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op85,7),(op56,2130706391),(op64,35),(op79,2),(op66,2130706431)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op85,21),(op56,2130706307),(op64,105)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op79,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op64,10),(op56,2130706419),(op85,4)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op86,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op85,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank81 : Rank 6 2 8 11 6 1466178 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op79,2),(op66,2130706431),(op69,7),(op56,2130706391),(op64,35)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op69,21),(op56,2130706307),(op64,105)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op79,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op64,10),(op56,2130706419),(op69,4)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op70,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op69,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank82 : Rank 6 2 9 2 2 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank83 : Rank 6 2 9 3 3 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank84 : Rank 6 2 9 4 4 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank85 : Rank 6 2 9 5 5 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else []) (by decide +kernel)

theorem rank86 : Rank 6 2 9 6 6 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op67,1420470955),(op52,710235478),(op63,473490320),(op49,1420470958),(op48,1420470956),(op47,1420470952)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op63,1420470954),(op67,1065353217),(op52,1065353216),(op49,2),(op47,1065353214)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op63,4),(op49,12),(op48,2),(op47,2130706417)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op63,60),(op49,120),(op48,20),(op47,2130706268)] else []) (by decide +kernel)

theorem rank87 : Rank 6 2 9 7 5 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op71,745747252),(op51,958817896),(op52,1065353224),(op67,1065353218),(op54,958817893),(op47,1598029824)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op54,976573782),(op51,266338304),(op52,1598029824),(op71,585944269),(op67,532676608),(op47,1651297486)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op51,1278423860),(op52,1),(op54,497164834),(op71,639211930),(op47,1278423860)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op51,1811100468),(op54,958817895),(op71,1171888538),(op47,958817895)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,1278423860),(op52,1),(op54,1704565146),(op47,1278423860)] else []) (by decide +kernel)

theorem rank88 : Rank 6 2 9 7 6 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op67,1420470955),(op52,355117738),(op54,23674516),(op51,2107031917),(op49,710235478),(op48,1302098376),(op47,284094191)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op54,284094191),(op51,1846612242),(op52,1065353217),(op67,1065353217),(op49,4),(op48,710235478),(op47,213070638)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,2130706431),(op54,1278423860),(op51,852282573),(op49,6),(op48,1),(op47,426141279)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,2130706431),(op52,2130706418),(op54,3),(op49,30),(op48,5),(op47,2130706394)] else []) (by decide +kernel)

theorem rank89 : Rank 6 2 9 8 4 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op63,4),(op51,1278423860),(op52,4)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op67,1065353218),(op51,1619336889),(op62,1491494504),(op52,213070640),(op63,1704565140)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op52,852282575),(op51,511369544),(op67,532676608),(op62,1171888538),(op63,1846612244)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op62,1278423860),(op51,1590927470),(op52,994329669),(op63,1562518051)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op62,213070643),(op52,639211931),(op51,383527158),(op63,852282574)] else []) (by decide +kernel)

theorem rank90 : Rank 6 2 9 8 6 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op71,355117738),(op51,1183725798),(op54,1302098373),(op62,1420470957),(op52,1893961291),(op63,10)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op67,1065353218),(op54,958817894),(op51,426141287),(op63,2130706428),(op71,745747252)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op63,355117743),(op54,1852530870),(op51,1112702249),(op52,118372586),(op67,532676608),(op62,1420470956),(op71,2006415224)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op62,1420470956),(op51,1751914179),(op52,1183725802),(op54,1160051279),(op63,1420470958),(op71,2059682885)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op54,1988659337),(op51,1633541599),(op52,1420470959),(op62,1065353217),(op63,2),(op71,1704565146)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,236745168),(op54,1893961272),(op51,946980638),(op63,4),(op71,710235477),(op62,710235479)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1420470958),(op52,1420470977),(op54,1775588690),(op63,10),(op71,1065353214),(op62,5)] else []) (by decide +kernel)

theorem rank91 : Rank 6 2 9 9 3 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op62,2130706412),(op55,42)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op64,15)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op55,1065353220),(op64,1065353214),(op62,1065353215)] else []) (by decide +kernel)

theorem rank92 : Rank 6 2 9 9 6 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op73,372873627),(op55,1997537277),(op52,998768642),(op62,1891001962),(op63,799014915),(op72,1420470953)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op72,2130706428),(op52,1131937793),(op62,1731198977),(op55,133169156),(op63,1331691521),(op64,15),(op73,266338300)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op64,1065353214),(op52,1414922241),(op62,1844392757),(op55,166461438),(op63,1131937793),(op72,1242912086),(op73,119852238)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op63,1775588694),(op62,1598029826),(op55,1598029823),(op52,1154132651),(op73,1065353217)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op62,1171888538),(op63,1065353217),(op72,2130706432),(op52,1065353217),(op73,958817895)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,332922880),(op63,266338304),(op62,985451726),(op55,665845759),(op72,710235478),(op73,479408948)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op73,1)] else []) (by decide +kernel)

theorem rank93 : Rank 6 2 9 10 2 1673404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op62,2130706430)] else []) (by decide +kernel)

theorem rank94 : Rank 6 2 9 10 6 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op72,781259028),(op56,1384959130),(op61,1107967353),(op55,1278423843),(op62,1875021670),(op63,426141288),(op64,532676645)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op64,1598029851),(op56,1598029809),(op62,639211932),(op61,1491494501),(op72,1065353213)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op63,1278423860),(op61,607251336),(op55,639211925),(op56,1891001948),(op62,884243172),(op64,932184070),(op72,656967818)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op62,426141287),(op56,7),(op61,1704565146),(op64,2130706428),(op72,710235477)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op61,1981556985),(op55,852282569),(op62,1427573312),(op63,639211930),(op56,1278423843),(op64,12),(op72,1704565147)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op62,639211930),(op61,1491494503),(op56,1598029830),(op64,1598029821),(op72,1775588694)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank95 : Rank 6 2 9 11 6 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op76,4),(op70,710235477),(op63,1420470956),(op59,2130706321),(op56,98),(op69,14)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op69,28),(op56,168),(op59,2130706237)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op76,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op59,710235459),(op56,14),(op69,1420470960)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op70,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op69,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank96 : Rank 6 2 9 12 5 1598256 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op76,4),(op70,710235477),(op63,1420470956),(op59,2130706321),(op56,98),(op69,14)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op69,28),(op56,168),(op59,2130706237)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op76,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op59,710235459),(op56,14),(op69,1420470960)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op70,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op69,1)] else []) (by decide +kernel)

theorem rank97 : Rank 6 2 10 2 2 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank98 : Rank 6 2 10 3 3 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank99 : Rank 6 2 10 4 4 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank100 : Rank 6 2 10 5 5 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else []) (by decide +kernel)

theorem rank101 : Rank 6 2 10 6 6 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank102 : Rank 6 2 10 7 6 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank103 : Rank 6 2 10 8 5 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op62,1278423860),(op51,591862898),(op52,2130706432),(op49,1988659342),(op48,1751914179),(op47,1633541593)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op52,1),(op51,1846612242),(op62,213070643),(op49,1278423857),(op48,1988659337),(op47,213070647)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,284094191),(op52,2130706432),(op49,4),(op48,1420470956),(op47,2130706428)] else []) (by decide +kernel)

theorem rank104 : Rank 6 2 10 8 6 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank105 : Rank 6 2 10 9 4 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op54,2),(op51,2130706432),(op52,2130706428)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op81,2130706427),(op55,2),(op51,162339538),(op52,1521933166),(op54,243509306)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op52,456579949),(op51,612155340),(op81,1),(op55,1420470955),(op54,314532855)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op55,710235478),(op51,1731621736),(op52,1674126483),(op54,2029244222)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op55,1065353216),(op52,152193316),(op51,385556402),(op54,152193317)] else []) (by decide +kernel)

theorem rank106 : Rank 6 2 10 9 5 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op81,2130706427),(op55,2),(op51,284094192),(op52,3),(op54,2130706431),(op47,121754654)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op54,71023548),(op51,1799263210),(op81,1),(op55,1420470955),(op47,1187107870)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op55,710235478),(op51,1609867083),(op52,1065353218),(op54,142047095),(op47,2008951780)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op52,1598029824),(op51,248582417),(op55,1065353216),(op54,426141287),(op47,1993732448)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,1278423860),(op52,1),(op54,1704565146),(op47,1278423860)] else []) (by decide +kernel)

theorem rank107 : Rank 6 2 10 9 6 1730334 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op81,2130706427),(op55,1536090683),(op51,9910263),(op52,1288334123),(op54,1080218609),(op62,1635193311),(op47,1291165626)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op62,49551312),(op51,1930849473),(op52,2072896569),(op54,943126646),(op55,1337885435),(op81,1),(op47,138743675)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op55,247756562),(op51,670594428),(op52,1593900550),(op54,1361009380),(op62,1982052496),(op47,496928876)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op54,1734295934),(op51,1511315028),(op52,1511315028),(op55,941474936),(op62,74326968),(op47,1486539372)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,941474937),(op54,1625283046),(op51,1793757509),(op62,1932501183),(op55,1040577561),(op47,419062528)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,445961812),(op52,445961814),(op54,1734295933),(op62,1139680183),(op55,941474939),(op47,2095312639)] else []) (by decide +kernel)

theorem rank108 : Rank 6 2 10 10 3 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op55,1598029830),(op52,1864368128)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op56,21)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op52,133169152),(op56,1065353213),(op55,266338305)] else []) (by decide +kernel)

theorem rank109 : Rank 6 2 10 10 4 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op57,2130706391),(op55,28),(op52,2130706431),(op51,568188382)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op56,21),(op55,1065353234),(op51,355117739),(op52,532676609),(op57,2130706412)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op52,799014912),(op51,899631605),(op56,1065353213),(op55,1242912090),(op57,2130706426)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op55,1420470957),(op51,1048442848),(op52,456579950),(op57,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op55,1065353221),(op52,1445836508),(op51,2085048438),(op57,1065353209)] else []) (by decide +kernel)

theorem rank110 : Rank 6 2 10 10 6 1730334 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op77,710235483),(op55,12),(op51,568188382),(op52,2130706431),(op57,2130706419),(op61,1562518053)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op61,1242912078),(op51,355117739),(op52,532676609),(op55,1065353219),(op56,21),(op57,1598029830),(op77,5)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op57,1731198972),(op51,899631605),(op52,799014912),(op55,1775588697),(op56,1065353213),(op61,1985700025),(op77,1953147564)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op55,811697691),(op51,1048442848),(op57,2130706430),(op61,270565897),(op77,202924422),(op52,456579950)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op55,1978513117),(op51,2085048438),(op52,1445836508),(op57,1598029824),(op61,730527920),(op77,1826319801)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op55,1),(op57,1598029823),(op61,532676609),(op77,1420470955)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank111 : Rank 6 2 10 11 2 1805482 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op55,2130706426)] else []) (by decide +kernel)

theorem rank112 : Rank 6 2 10 11 3 1761248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op57,98),(op55,2130706377)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op56,21)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op55,1065353213),(op56,1065353213),(op57,7)] else []) (by decide +kernel)

theorem rank113 : Rank 6 2 10 11 6 1730334 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op77,852282590),(op56,426141169),(op52,1704565145),(op57,426141316),(op55,1704565138),(op59,852282730),(op61,2130706412)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op61,21),(op55,28),(op56,168),(op57,2130706384),(op59,2130706237),(op77,1420470946)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op59,994329721),(op56,1917635747),(op57,1873246082),(op55,923306117),(op52,2077438772),(op61,1464860667),(op77,1290261122)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op56,14),(op59,710235459),(op61,1065353220),(op55,1420470960),(op57,1775588686),(op77,1657216113)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op56,213070637),(op52,585944269),(op57,479408949),(op55,1384959181),(op59,426141295),(op61,266338303),(op77,1491494505)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op61,532676609),(op55,1),(op57,1598029823),(op77,1420470955)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op61,1)] else []) (by decide +kernel)

theorem rank114 : Rank 6 2 10 12 5 1730334 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op84,2130706431),(op59,196),(op52,1065353216),(op60,2130706217),(op78,6),(op83,1065353237)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op83,36),(op59,252),(op60,2130706145)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op78,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op60,2130706409),(op59,1420470974),(op83,710235483)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op84,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op83,1)] else []) (by decide +kernel)

theorem rank115 : Rank 6 2 10 13 4 1730334 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op78,6),(op74,2130706431),(op52,1065353216),(op59,196),(op60,2130706217)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op60,2130706145),(op59,252)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op78,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op59,1420470974),(op60,2130706409)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op74,1)] else []) (by decide +kernel)

theorem rank116 : Rank 6 2 11 2 2 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank117 : Rank 6 2 11 3 3 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank118 : Rank 6 2 11 4 4 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank119 : Rank 6 2 11 5 5 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else []) (by decide +kernel)

theorem rank120 : Rank 6 2 11 6 6 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank121 : Rank 6 2 11 7 5 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op52,1420470955),(op51,1822937726),(op50,710235477),(op49,1420470960),(op48,1657216115),(op47,1775588691)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,284094191),(op52,2130706432),(op49,4),(op48,1420470956),(op47,2130706428)] else []) (by decide +kernel)

theorem rank122 : Rank 6 2 11 7 6 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank123 : Rank 6 2 11 8 4 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op51,307768707),(op50,710235477),(op49,710235481),(op48,1893961274),(op47,1065353215)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank124 : Rank 6 2 11 8 6 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank125 : Rank 6 2 11 9 3 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op87,5),(op51,1491494503),(op47,1065353215)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op51,1828856355),(op87,355117738),(op47,1331691521)] else []) (by decide +kernel)

theorem rank126 : Rank 6 2 11 9 6 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,1846612242),(op51,284094191),(op50,1420470958),(op53,4),(op49,2130706427),(op48,2130706424),(op47,852282584)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,2130706432),(op54,2),(op50,20),(op53,30),(op49,2130706373),(op48,2130706363),(op47,99)] else []) (by decide +kernel)

theorem rank127 : Rank 6 2 11 10 2 2021380 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op51,1846612242)] else []) (by decide +kernel)

theorem rank128 : Rank 6 2 11 10 5 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op90,684869923),(op87,5),(op51,710235478),(op54,355117738),(op57,532676612),(op47,1788271471)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op87,355117738),(op51,591862898),(op54,651049188),(op57,1331691520),(op90,418531621),(op47,944866841)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op57,1065353217),(op51,639211930),(op54,1136376764),(op90,304386633),(op47,1232765865)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op54,1917635790),(op51,1491494503),(op57,1598029824),(op90,1141449875),(op47,1133840209)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,1846612242),(op54,852282573),(op90,1775588694),(op47,639211930)] else []) (by decide +kernel)

theorem rank129 : Rank 6 2 11 10 6 1869072 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op57,901452721),(op51,256777442),(op54,152973795),(op55,819502475),(op49,1990220297),(op48,2107292077),(op47,1642517099)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op55,245850741),(op51,1270228835),(op54,450726361),(op57,163900496),(op49,1814612621),(op48,2078024131),(op47,1568761880)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,819502474),(op51,1147303464),(op55,1802905443),(op57,491701485),(op49,725845051),(op48,476091914),(op47,1662419302)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1147303464),(op54,819502474),(op55,1802905441),(op57,491701488),(op49,117071785),(op48,374629703),(op47,1814612618)] else []) (by decide +kernel)

theorem rank130 : Rank 6 2 11 11 4 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op65,852282590),(op51,1534108632),(op57,126),(op58,1448880193)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op59,28),(op58,1278423871),(op65,1420470946)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op58,1818202791),(op57,21),(op59,710235473),(op51,1590927470),(op65,1041678704)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op58,284094192),(op65,1893961273)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op57,1065353227),(op58,255684756),(op65,213070644),(op51,63921193)] else []) (by decide +kernel)

theorem rank131 : Rank 6 2 11 11 6 1869072 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op65,524481540),(op54,1802905439),(op51,157344476),(op57,1311204004),(op58,989958947),(op59,28),(op47,928769469)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op59,710235473),(op54,2097926335),(op51,1964620598),(op57,983402961),(op58,1346169405),(op65,156616037),(op47,590041782)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op58,1164786183),(op51,823873154),(op54,142047096),(op65,1089027736),(op47,47349032)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op57,594139292),(op51,1669326540),(op54,1303008934),(op58,694938100),(op65,947891194),(op47,1537250058)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,1442324355),(op51,347469049),(op57,1475104452),(op58,996515010),(op65,447994689),(op47,671992029)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,442531336),(op54,1475104454),(op57,1557054697),(op58,786722380),(op65,764868979),(op47,259509117)] else []) (by decide +kernel)

theorem rank132 : Rank 6 2 11 12 2 1937560 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op57,2130706419)] else []) (by decide +kernel)

theorem rank133 : Rank 6 2 11 12 3 1893326 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op58,1704565348),(op57,2130706307)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op59,28)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op57,2130706426),(op59,710235473),(op58,1704565159)] else []) (by decide +kernel)

theorem rank134 : Rank 6 2 11 12 5 1869072 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op65,1420470946),(op58,1278423871),(op59,28)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op60,710235459),(op57,7),(op58,1909744272),(op59,157830116),(op65,184135126),(op47,946980637)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op59,552405357),(op60,1420470974),(op65,52610034),(op58,1215291819)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op58,1373121914),(op57,1598029830),(op60,2130706405),(op59,236745181),(op65,1696673642),(op47,621456043)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op60,8),(op59,236745153),(op65,1341555902),(op58,94698064)] else []) (by decide +kernel)

theorem rank135 : Rank 6 2 11 13 4 1869072 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op80,2130706028),(op60,360)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op88,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op60,24),(op80,2130706403)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op74,1)] else []) (by decide +kernel)

theorem rank136 : Rank 6 2 12 2 2 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank137 : Rank 6 2 12 3 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank138 : Rank 6 2 12 4 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank139 : Rank 6 2 12 5 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else []) (by decide +kernel)

theorem rank140 : Rank 6 2 12 6 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op52,1),(op50,4),(op53,6),(op49,2130706421),(op48,2130706419),(op47,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,1),(op52,30),(op50,60),(op53,90),(op49,2130706193),(op48,2130706213),(op47,375)] else []) (by decide +kernel)

theorem rank141 : Rank 6 2 12 7 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,1846612242),(op51,284094191),(op50,1420470958),(op53,4),(op49,2130706427),(op48,2130706424),(op47,852282584)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,2130706432),(op54,2),(op50,20),(op53,30),(op49,2130706373),(op48,2130706363),(op47,99)] else []) (by decide +kernel)

theorem rank142 : Rank 6 2 12 8 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op51,1207400312),(op50,2),(op53,3),(op49,2130706429),(op48,710235471),(op47,1065353224)] else []) (by decide +kernel)

theorem rank143 : Rank 6 2 12 8 6 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,1846612242),(op51,284094191),(op50,1420470958),(op53,4),(op49,2130706427),(op48,2130706424),(op47,852282584)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,2130706432),(op54,2),(op50,20),(op53,30),(op49,2130706373),(op48,2130706363),(op47,99)] else []) (by decide +kernel)

theorem rank144 : Rank 6 2 12 9 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op51,307768707),(op50,710235477),(op49,710235481),(op48,1893961274),(op47,1065353215)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else []) (by decide +kernel)

theorem rank145 : Rank 6 2 12 9 6 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,1846612242),(op51,284094191),(op50,1420470958),(op53,4),(op49,2130706427),(op48,2130706424),(op47,852282584)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op51,2130706432),(op54,2),(op50,20),(op53,30),(op49,2130706373),(op48,2130706363),(op47,99)] else []) (by decide +kernel)

theorem rank146 : Rank 6 2 12 10 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else []) (by decide +kernel)

theorem rank147 : Rank 6 2 12 10 5 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,284094191),(op50,710235479),(op53,2),(op49,2130706431),(op48,1420470951),(op47,1278423864)] else []) (by decide +kernel)

theorem rank148 : Rank 6 2 12 10 6 2078310 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op57,1147303464),(op54,983402969),(op50,1038036469),(op53,327800992),(op49,1077060392),(op48,999012535),(op47,924867083)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op54,1966805938),(op57,163900496),(op50,655601984),(op53,655601984),(op49,1240960879),(op48,70243059),(op47,1088767584)] else []) (by decide +kernel)

theorem rank149 : Rank 6 2 12 11 2 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else []) (by decide +kernel)

theorem rank150 : Rank 6 2 12 11 4 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op58,213070644),(op54,923306121),(op49,1065353217),(op48,1242912086),(op47,130209837)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op58,1811100467),(op49,532676609),(op48,1864368129),(op47,976573781)] else []) (by decide +kernel)

theorem rank151 : Rank 6 2 12 11 5 2078310 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op65,591862900),(op54,35511774),(op58,35511774),(op49,532676610),(op48,88779435),(op47,1521087646)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op58,932184064),(op54,1038719386),(op65,1509250388),(op49,1198522368),(op48,199753728),(op47,901111263)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op54,319605965),(op58,2024171111),(op65,355117740),(op49,532676609),(op48,1864368129),(op47,1260667972)] else []) (by decide +kernel)

theorem rank152 : Rank 6 2 12 11 6 2025404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op48,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op49,1),(op47,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op53,1),(op49,2),(op48,2130706431),(op47,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op50,1),(op49,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op58,1544762164),(op54,585944269),(op50,1521933168),(op53,1598029827),(op49,2016561443),(op48,1274619022),(op47,911891627)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op54,266338304),(op58,1864368130),(op50,1521933170),(op53,532676612),(op49,418531613),(op48,2073633931),(op47,894135744)] else []) (by decide +kernel)

theorem rank153 : Rank 6 2 12 12 3 2084970 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op68,2130706403)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op60,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op58,426141288),(op60,2130706427),(op68,710235476)] else []) (by decide +kernel)

theorem rank154 : Rank 6 2 12 12 4 2078310 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op68,30),(op58,21),(op54,1065353218),(op65,35)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op65,1065353206),(op58,1704565159),(op60,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op60,2130706427),(op58,426141288),(op54,958817895),(op65,1598029830),(op68,710235482)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op65,1893961273),(op58,284094192)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op58,213070644),(op54,319605965),(op65,355117740),(op68,2)] else []) (by decide +kernel)

theorem rank155 : Rank 6 2 12 12 5 2025404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op68,6),(op58,852282590),(op54,1917635790),(op60,36),(op65,1065353213),(op47,852282573)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op65,1913690034),(op54,1763751436),(op58,1041678697),(op60,2130706427),(op68,1893961271),(op47,173613117)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op58,1751914177),(op65,1499386004),(op68,1183725793),(op54,2083357401),(op47,741801499)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op68,1),(op47,923306121)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op58,1846612241),(op65,1657216113),(op68,1420470954),(op54,284094191),(op47,1231074828)] else []) (by decide +kernel)

theorem rank156 : Rank 6 2 12 13 3 2047396 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op80,45)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op58,426141288),(op80,1065353209),(op47,1538843535)] else []) (by decide +kernel)

theorem rank157 : Rank 6 2 12 13 4 2025404 :=
  ranked (W:=fun e =>
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op47,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op65,1065353206),(op58,1704565159),(op60,36)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op68,710235479),(op58,1917635789),(op65,532676610),(op60,2130706427),(op47,639211930)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op65,1893961273),(op58,284094192)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op68,1),(op47,923306121)] else []) (by decide +kernel)

theorem rank158 : Rank 7 1 11 3 3 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else []) (by decide +kernel)

theorem rank159 : Rank 7 1 11 4 4 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else []) (by decide +kernel)

theorem rank160 : Rank 7 1 11 5 5 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op98,1),(op93,2130706419),(op92,710235475),(op91,22)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op94,1),(op98,2130706431),(op93,40),(op92,710235487),(op91,2130706347)] else []) (by decide +kernel)

theorem rank161 : Rank 7 1 11 6 6 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op98,1),(op93,2130706419),(op92,710235475),(op91,22)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op94,1),(op98,2130706431),(op93,40),(op92,710235487),(op91,2130706347)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,1),(op94,532676607),(op93,30),(op92,10),(op91,2130706323)] else []) (by decide +kernel)

theorem rank162 : Rank 7 1 11 7 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op98,1),(op93,2130706419),(op92,710235475),(op91,22)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op94,1),(op98,2130706431),(op93,40),(op92,710235487),(op91,2130706347)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,1),(op94,532676607),(op93,30),(op92,10),(op91,2130706323)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op96,1),(op93,420),(op92,140),(op91,2130704858)] else []) (by decide +kernel)

theorem rank163 : Rank 7 1 11 8 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op98,1),(op93,2130706419),(op92,710235475),(op91,22)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op94,1),(op98,2130706431),(op93,40),(op92,710235487),(op91,2130706347)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,1),(op94,532676607),(op93,30),(op92,10),(op91,2130706323)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op96,1),(op93,420),(op92,140),(op91,2130704858)] else []) (by decide +kernel)

theorem rank164 : Rank 7 1 11 9 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op91,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op92,1),(op91,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op93,1),(op91,2130706431)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op109,1065353216),(op94,1065353217),(op93,6),(op92,2),(op91,2130706412)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op109,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,1),(op94,532676607),(op93,30),(op92,10),(op91,2130706323)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op96,1),(op93,420),(op92,140),(op91,2130704858)] else []) (by decide +kernel)

theorem rank165 : Rank 7 1 11 10 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op104,1614171541),(op99,1743305264),(op95,387401169),(op94,48425147),(op100,1730391891),(op96,400314542),(op103,387401169)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op103,968502920),(op94,1719092695),(op99,96850295),(op95,2033856138),(op100,1687962239),(op96,442744194),(op104,1549604681)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op100,217682562),(op96,1913023871),(op103,1210628656),(op94,351082309),(op99,1985430994),(op95,145275439),(op104,1937005848)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op99,435826317),(op95,1694880116),(op94,1077459505),(op100,645668616),(op96,1485037817),(op104,2001572712),(op103,629526899)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op94,121062865),(op99,96850292),(op95,2033856141),(op100,1951763988),(op96,178942445),(op104,839369199),(op103,2033856142)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,2033856140),(op94,1719092691),(op100,1586500028),(op96,544206405),(op104,839369203),(op99,96850294),(op103,2033856139)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op100,1)] else []) (by decide +kernel)

theorem rank166 : Rank 7 1 11 11 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op106,1720955194),(op94,686333322),(op99,122925371),(op95,2007781062),(op103,286825868),(op104,327800987)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op104,655601971),(op99,1311203959),(op95,819502474),(op94,1106328342),(op103,573651736),(op106,1311203953)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op103,286825866),(op94,1751686538),(op99,122925371),(op95,2007781062),(op104,1748271946),(op106,655601980)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op99,860477598),(op95,1270228835),(op94,1075596998),(op103,2007781064),(op104,163900492),(op106,327800987)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op106,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op95,573651732),(op94,1413641768),(op103,81950248),(op99,1557054702),(op104,1311203958),(op106,491701483)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op100,1)] else []) (by decide +kernel)

theorem rank167 : Rank 7 1 11 12 6 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op104,1911369007),(op97,1692031581),(op102,1911369007),(op103,1558862425),(op101,571844008)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op103,940017543),(op101,1190688890),(op97,2005370764),(op102,1002685376),(op104,1002685378)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op102,282005265),(op103,2028871199),(op101,101835234),(op97,564010526),(op104,1702476219)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op97,1316024563),(op102,1723365496),(op103,383840497),(op101,1746865936),(op104,1723365497)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op101,1)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op99,1),(op101,1989703801),(op104,2068038597),(op97,2005370761),(op102,2068038597),(op103,141002631)] else []) (by decide +kernel)

theorem rank168 : Rank 7 1 11 13 5 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op107,9),(op105,12),(op97,2130706421)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op105,8),(op97,2130706425),(op102,6)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op107,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op105,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op101,1)] else []) (by decide +kernel)

theorem rank169 : Rank 7 1 11 14 4 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op108,9),(op97,2130706421)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op102,6),(op97,2130706425)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op108,1)] else []) (by decide +kernel)

theorem rank170 : Rank 7 2 9 3 3 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else []) (by decide +kernel)

theorem rank171 : Rank 7 2 9 4 4 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else []) (by decide +kernel)

theorem rank172 : Rank 7 2 9 5 5 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op132,1),(op113,2130706427),(op115,2),(op110,2130706424),(op111,2130706409)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op132,2130706431),(op113,24),(op115,2130706429),(op110,24),(op111,54)] else []) (by decide +kernel)

theorem rank173 : Rank 7 2 9 6 6 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op132,2130706432),(op128,1),(op113,3),(op110,17),(op111,19)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op132,710235478),(op128,1420470955),(op110,710235473),(op111,1420470950)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op128,2),(op132,2130706432),(op110,19),(op111,20)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op128,2130706429),(op113,12),(op132,2),(op110,2130706401),(op111,2130706399)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else []) (by decide +kernel)

theorem rank174 : Rank 7 2 9 7 7 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op132,2),(op117,852282572),(op114,1278423861),(op112,532676615),(op113,36),(op128,2130706425),(op125,2130706399)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,35),(op132,2130706431),(op117,1278423861),(op114,852282572),(op112,1598029818),(op113,2130706397),(op128,8)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op128,2130706418),(op117,1704565144),(op114,426141289),(op112,1065353230),(op113,75),(op132,3),(op125,2130706382)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,2130706409),(op128,5),(op117,852282574),(op114,1278423859),(op112,1065353212),(op125,18),(op132,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282572),(op114,1278423861),(op112,532676615),(op113,36),(op128,2130706427),(op125,2130706418),(op132,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1065353204),(op117,426141289),(op114,1704565144),(op113,2130706373),(op128,12),(op125,36),(op132,2130706431)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op125,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,105),(op113,420),(op125,105)] else []) (by decide +kernel)

theorem rank175 : Rank 7 2 9 8 6 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op145,1755296252),(op131,91315990),(op132,710235478),(op113,1065353217),(op133,1193195603),(op125,1065353213)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,1065353221),(op145,375410181),(op131,2039390443),(op132,1420470955),(op113,1065353216),(op133,937510830)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op133,724440188),(op131,91315990),(op112,1065353217),(op113,9),(op125,1065353221),(op145,730527920)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,2130706431),(op133,468755415),(op131,1390032292),(op112,1775588694),(op125,1065353216),(op145,466726171)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op113,1065353227),(op131,2039390443),(op112,1),(op125,1065353221),(op145,456579950)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,2130706432),(op113,2130706424),(op131,182631980),(op125,2130706430),(op145,1217546533)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op131,1116084322),(op112,1420470957),(op113,15),(op125,6)] else []) (by decide +kernel)

theorem rank176 : Rank 7 2 9 8 7 1644502 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op133,1811100470),(op114,319605963),(op112,532676599),(op128,1065353222),(op113,532676552),(op132,1065353215),(op125,1811100487)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,319605947),(op133,319605963),(op114,1811100470),(op112,1598029834),(op128,1065353211),(op113,1598029881),(op132,1065353218)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op132,2130706429),(op128,12),(op113,1065353107),(op125,1491494558),(op133,1491494507),(op114,639211926),(op112,1065353198)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op132,710235479),(op128,2130706429),(op125,213070626),(op133,213070642),(op114,1917635791),(op112,355117745),(op113,1065353254)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op128,1065353224),(op132,1065353214),(op125,1811100506),(op133,1811100470),(op114,319605963),(op112,532676599),(op113,532676552)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1065353236),(op128,2130706418),(op113,1065353341),(op132,5),(op125,639211860),(op133,639211926),(op114,1491494507)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op125,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op131,1),(op114,21),(op112,70),(op113,315),(op125,84)] else []) (by decide +kernel)

theorem rank177 : Rank 7 2 9 9 5 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op143,5),(op116,182631980),(op123,121754655),(op113,1278423864),(op133,681826057),(op125,511369547)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,1619336887),(op143,2130706428),(op116,1948074453),(op123,2008951778),(op113,852282569),(op133,1448880376)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op133,724440188),(op116,365263960),(op123,1461055840),(op113,1491494507),(op125,809668447)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,213070643),(op133,468755415),(op116,1298716302),(op123,933452342),(op125,1150581474)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op123,913159900),(op116,182631980),(op113,1278423861),(op125,852282574)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op123,304386633),(op125,426141287)] else []) (by decide +kernel)

theorem rank178 : Rank 7 2 9 9 7 1644502 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op143,5),(op131,46119188),(op116,1743305261),(op123,341281984),(op133,774802344),(op113,1355904117),(op139,1265510477),(op125,1420470970)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,710235464),(op143,2130706428),(op131,2084587245),(op116,387401172),(op123,1789424449),(op133,1355904089),(op113,774802316),(op139,865195956)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op139,1271967171),(op123,1235994208),(op116,1480425898),(op131,1544992760),(op133,387401172),(op113,1743305269),(op125,710235481)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,839369200),(op139,1706717376),(op123,1008472886),(op116,926995656),(op131,195237891),(op133,2001572709),(op125,1183725796)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op133,503621521),(op123,368953495),(op116,813542456),(op131,948210482),(op113,1627084916),(op139,2001572709),(op125,994329671)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op131,747130827),(op116,1577276191),(op123,1937005848),(op133,619841870),(op113,1937005846),(op139,387401172),(op125,1278423859)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op123,295162796),(op116,1466590142),(op131,368953495),(op133,1937005847),(op113,193700588),(op139,322834310),(op125,710235480)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,1743305264),(op123,2066139572),(op131,451968031),(op133,774802331),(op113,1355904095),(op139,129133737),(op125,710235480)] else []) (by decide +kernel)

theorem rank179 : Rank 7 2 9 10 4 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op134,34),(op131,1400178513),(op127,7),(op133,1704565149)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op133,1643687819),(op127,2130706426),(op131,310184474),(op134,1826319780)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op134,2130706427)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op134,1217546538),(op131,1417572035),(op133,243509307)] else []) (by decide +kernel)

theorem rank180 : Rank 7 2 9 10 6 1644502 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op151,781259028),(op131,591862898),(op127,7),(op133,1093762635),(op134,710235487),(op145,1444145472),(op125,1704565145)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,426141289),(op151,1349447405),(op131,1538843535),(op127,2130706426),(op133,1036943798),(op134,1420470946),(op145,686560961)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op145,852282573),(op131,1948074453),(op133,1448880376),(op134,6),(op151,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op134,710235477),(op133,625007220),(op131,216452717),(op145,216452717),(op125,426141287),(op151,994329669)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op134,2),(op145,1207400312),(op131,1390032292),(op133,1661951018),(op151,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op145,1217546533),(op125,1704565147),(op151,426141286)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op151,1)] else []) (by decide +kernel)

theorem rank181 : Rank 7 2 9 11 3 1675416 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op119,710235487)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op141,1)] else []) (by decide +kernel)

theorem rank182 : Rank 7 2 9 11 5 1644502 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op141,2130706432),(op125,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op141,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op134,2130706391),(op129,42)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op127,2130706426),(op119,7),(op141,532676608),(op125,1598029825)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op129,7),(op134,2130706427)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op119,7),(op129,7),(op127,2130706427),(op134,2130706427),(op141,1445836508),(op125,684869925)] else []) (by decide +kernel)

theorem rank183 : Rank 7 2 9 12 4 1644502 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op152,7),(op127,7)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op125,1),(op152,2130706426),(op127,2130706426)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op134,2130706427)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op152,1)] else []) (by decide +kernel)

theorem rank184 : Rank 7 2 10 3 3 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else []) (by decide +kernel)

theorem rank185 : Rank 7 2 10 4 4 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else []) (by decide +kernel)

theorem rank186 : Rank 7 2 10 5 5 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op132,1),(op113,2130706427),(op115,2),(op110,2130706424),(op111,2130706409)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op132,2130706431),(op113,24),(op115,2130706429),(op110,24),(op111,54)] else []) (by decide +kernel)

theorem rank187 : Rank 7 2 10 6 6 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op128,1),(op113,2130706430),(op115,1),(op110,5),(op111,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op128,2130706431),(op113,18),(op115,2130706431),(op110,2130706429),(op111,10)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else []) (by decide +kernel)

theorem rank188 : Rank 7 2 10 7 7 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368130),(op113,4),(op115,1420470956),(op110,4),(op111,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676607),(op117,426141287),(op114,1704565146),(op113,4),(op115,1420470954),(op110,2130706431),(op111,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,105),(op113,420),(op110,105),(op111,105)] else []) (by decide +kernel)

theorem rank189 : Rank 7 2 10 8 6 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op128,10),(op117,6),(op112,1598029808),(op113,1065353162),(op126,2130706427),(op118,476872392)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op118,172485759),(op112,532676624),(op113,1065353267),(op128,2130706423),(op117,2130706427),(op126,6)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op126,2130706424),(op114,1704565147),(op112,1598029803),(op117,426141295),(op113,1598029764),(op118,715308588),(op128,12)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1598029842),(op126,3),(op114,852282573),(op112,1598029831),(op117,1278423857),(op118,410921955),(op128,2130706429)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,426141289),(op114,1704565147),(op112,2130706426),(op113,532676591),(op126,2130706430),(op118,1537152498),(op128,3)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,9),(op117,1278423855),(op114,852282572),(op113,1065353239),(op126,6),(op118,821843910),(op128,2130706427)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,2130706428),(op113,2130706423),(op118,101462211)] else []) (by decide +kernel)

theorem rank190 : Rank 7 2 10 8 7 1807494 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op126,1278423858),(op114,1704565147),(op112,3),(op117,1278423861),(op113,1598029848),(op110,2024171116),(op111,1171888544)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1598029818),(op126,1704565147),(op114,852282573),(op112,2130706432),(op117,1704565146),(op110,745747251),(op111,319605964)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,1704565147),(op114,1704565147),(op112,1864368132),(op113,1065353236),(op126,852282572),(op110,639211935),(op111,426141292)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676603),(op117,852282572),(op114,852282572),(op113,2130706406),(op126,426141289),(op110,852282569),(op111,1278423855)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,105),(op113,420),(op110,105),(op111,105)] else []) (by decide +kernel)

theorem rank191 : Rank 7 2 10 9 5 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op139,1917635791),(op112,958817892),(op123,913159900),(op113,1491494489),(op128,1),(op114,1789793403)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op114,1832407533),(op112,106535324),(op113,639211941),(op139,213070642),(op123,1217546533),(op128,2130706432)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op123,1826319800),(op112,1598029822),(op113,1065353209),(op114,1278423859),(op139,1917635791)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1065353217),(op123,101462211),(op112,1953147564),(op114,355117739),(op139,781259025)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op123,913159900),(op112,639211929),(op113,1704565144),(op114,340913029)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op123,304386633),(op114,1875021661),(op112,852282573),(op113,852282572)] else []) (by decide +kernel)

theorem rank192 : Rank 7 2 10 9 6 1807494 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op139,1917635791),(op114,809668444),(op112,1704565144),(op123,913159900),(op113,2002864034),(op128,1),(op116,164368782)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,1875021661),(op114,42614129),(op112,2024171113),(op113,553983682),(op139,213070642),(op123,1217546533),(op128,2130706432)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op123,1826319800),(op114,1491494502),(op112,1065353213),(op113,213070634),(op116,1856758463),(op139,1917635791)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1065353217),(op123,101462211),(op114,355117739),(op112,1953147564),(op139,781259025)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op123,913159900),(op114,255684771),(op112,426141284),(op113,1193195596),(op116,1509757701)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,213070645),(op123,304386633),(op114,340913030),(op113,170456518),(op116,694001524)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,2130706432),(op112,1065353214),(op113,2130706427),(op116,1217546533)] else []) (by decide +kernel)

theorem rank193 : Rank 7 2 10 9 7 1776580 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op128,4),(op117,1278423861),(op114,681826050),(op112,1171888537),(op113,1619336867),(op123,1826319800),(op116,535720474),(op118,1899372592)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op118,48701861),(op116,1777617939),(op114,1875021670),(op112,2024171111),(op113,1789793421),(op128,2130706429),(op117,852282572),(op123,304386633)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op123,608773267),(op116,803580711),(op114,596597789),(op112,2024171113),(op117,1278423861),(op113,1363652105),(op118,718352455),(op128,3)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1534108632),(op123,1217546533),(op116,2045478176),(op114,937510835),(op112,1811100466),(op117,1704565146),(op118,998388157),(op128,2130706432)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op114,767054313),(op112,852282573),(op113,170456512),(op123,913159900),(op116,633124197),(op118,584422336)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,426141279),(op114,1022739096),(op113,937510819),(op123,304386633),(op116,1960249919),(op118,1996776314)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,5),(op112,2130706423),(op113,2130706415),(op118,304386633),(op116,1826319800)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,3),(op114,42),(op112,1065353164),(op113,2130706349),(op118,2130706431)] else []) (by decide +kernel)

theorem rank194 : Rank 7 2 10 10 4 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op127,7),(op113,1235809729),(op121,745747247),(op116,1272336127)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,675738326),(op113,1747179276),(op127,2130706426),(op121,1384959186)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,1811100470),(op113,2027214978),(op116,1646296848)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,176544247),(op121,106535321),(op116,1399308837)] else []) (by decide +kernel)

theorem rank195 : Rank 7 2 10 10 5 1807494 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op127,7),(op121,745747247),(op113,1355129291),(op123,1278423862),(op116,1000214477),(op112,607251333)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,1221807946),(op112,2056131708),(op113,349435853),(op127,2130706426),(op121,1384959186),(op123,852282571)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op123,60877327),(op112,1855236529),(op121,1811100470),(op113,1829972436),(op116,807146384)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1094574333),(op123,1400178513),(op112,1334735387),(op121,106535321),(op116,532502673)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op112,852282573),(op113,1789793403),(op123,913159900),(op116,255684772)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op123,304386633),(op116,36526396),(op112,1491494503),(op113,255684771)] else []) (by decide +kernel)

theorem rank196 : Rank 7 2 10 10 7 1776580 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op131,127842388),(op116,937510828),(op120,1917635788),(op112,1598029816),(op113,383527127),(op127,7),(op121,745747247),(op123,1278423862)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op127,2130706426),(op112,355117747),(op121,1384959186),(op120,923306123),(op116,127842388),(op113,681826086),(op123,852282571),(op131,227275351)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op123,60877327),(op116,1515845439),(op120,395702619),(op112,1065353217),(op121,1811100470),(op113,170456515),(op131,158281048)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,298298898),(op123,1400178513),(op116,560071403),(op120,578334605),(op112,1598029824),(op121,106535321),(op131,1722828345)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op116,1887197126),(op112,2130706432),(op113,426141283),(op123,913159900),(op131,1461055840)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1065353216),(op120,2),(op116,487018611),(op113,1278423858),(op123,304386633),(op131,1339301187)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op120,1420470958),(op116,913159896),(op112,1775588692),(op113,2130706426),(op131,1927782012)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,2130706415),(op120,14),(op112,2130706426),(op113,2130706412),(op131,5)] else []) (by decide +kernel)

theorem rank197 : Rank 7 2 10 11 3 1843056 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op119,710235487)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op131,1014622111),(op119,1420470946)] else []) (by decide +kernel)

theorem rank198 : Rank 7 2 10 11 4 1807494 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op129,1420470974),(op119,710235487),(op116,202924422),(op123,1116084323)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op123,1319008744),(op129,710235459),(op119,1420470946),(op116,1927782011)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op129,2130706426)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op129,710235480),(op116,558042161),(op123,1471202061)] else []) (by decide +kernel)

theorem rank199 : Rank 7 2 10 11 7 1776580 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op146,101462210),(op116,78633213),(op123,1851685354),(op119,710235487),(op129,887794364),(op113,1704565148),(op139,1118620877),(op131,98925656)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op139,795685684),(op123,1919855274),(op116,917757407),(op119,1420470946),(op129,77681989),(op113,1491494500),(op131,935513293),(op146,488286892)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op131,332922880),(op116,1398276097),(op123,1997537281),(op129,1731198979),(op139,1052036303),(op146,532676608)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1065353216),(op131,213229178),(op116,1950769543),(op123,264752957),(op129,1808880982),(op139,143156838),(op146,1832661188)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op129,1464860674),(op131,656333678),(op116,1112913628),(op123,589749102),(op139,759064167),(op146,1902416458)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op129,1398276096),(op113,426141286),(op131,1437275634),(op116,265387096),(op123,466092032),(op139,685821133),(op146,2092658104)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op123,1150961957),(op116,166461440),(op129,1930952706),(op131,851331365),(op139,1697906689),(op146,2092658104)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op146,1)] else []) (by decide +kernel)

theorem rank200 : Rank 7 2 10 12 3 1807494 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op119,710235487)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op140,1)] else []) (by decide +kernel)

theorem rank201 : Rank 7 2 10 12 6 1776580 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op140,304386632),(op130,24),(op129,2130706409),(op122,12),(op119,2130706421),(op113,304386632)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op140,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op130,56),(op129,2130706377)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op122,12),(op119,2130706421),(op140,304386633),(op130,710235483),(op129,1420470950),(op113,304386633)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op129,2130706426),(op130,8)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op119,2130706425),(op129,2130706424),(op122,9),(op130,10),(op140,1445836508),(op113,1445836508)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op136,1)] else []) (by decide +kernel)

theorem rank202 : Rank 7 2 10 13 5 1776580 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op150,8),(op137,1420470946),(op119,710235487),(op148,710235487)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op148,2130706426),(op129,1420470953),(op137,710235487),(op119,1420470946),(op113,2130706432),(op150,2130706426)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op129,2130706426),(op148,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op150,1)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op148,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op137,1)] else []) (by decide +kernel)

theorem rank203 : Rank 7 2 11 3 3 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else []) (by decide +kernel)

theorem rank204 : Rank 7 2 11 4 4 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else []) (by decide +kernel)

theorem rank205 : Rank 7 2 11 5 5 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op142,1),(op113,13),(op115,2130706429),(op110,2130706408),(op111,38)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op142,2130706431),(op113,2130706419),(op115,8),(op110,56),(op111,2130706363)] else []) (by decide +kernel)

theorem rank206 : Rank 7 2 11 6 6 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op128,1),(op113,2130706430),(op115,1),(op110,5),(op111,2130706431)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op128,2130706431),(op113,18),(op115,2130706431),(op110,2130706429),(op111,10)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else []) (by decide +kernel)

theorem rank207 : Rank 7 2 11 7 6 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368130),(op113,4),(op115,1420470956),(op110,4),(op111,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676607),(op117,426141287),(op114,1704565146),(op113,4),(op115,1420470954),(op110,2130706431),(op111,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else []) (by decide +kernel)

theorem rank208 : Rank 7 2 11 7 7 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368130),(op113,4),(op115,1420470956),(op110,4),(op111,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676607),(op117,426141287),(op114,1704565146),(op113,4),(op115,1420470954),(op110,2130706431),(op111,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,105),(op113,420),(op110,105),(op111,105)] else []) (by decide +kernel)

theorem rank209 : Rank 7 2 11 8 5 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op112,1864368129),(op113,2130706431),(op115,1420470956),(op110,2),(op111,1065353214)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676609),(op117,426141287),(op113,16),(op115,1420470954),(op110,2),(op111,11)] else []) (by decide +kernel)

theorem rank210 : Rank 7 2 11 8 7 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368130),(op113,4),(op115,1420470956),(op110,4),(op111,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676607),(op117,426141287),(op114,1704565146),(op113,4),(op115,1420470954),(op110,2130706431),(op111,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,105),(op113,420),(op110,105),(op111,105)] else []) (by decide +kernel)

theorem rank211 : Rank 7 2 11 9 4 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op117,1917635790),(op112,932184064),(op110,1065353215),(op111,1598029824)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op112,1997537281),(op117,1491494503),(op110,1),(op111,532676609)] else []) (by decide +kernel)

theorem rank212 : Rank 7 2 11 9 6 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op126,1278423858),(op114,1615785711),(op112,1797783551),(op117,1278423861),(op116,298045245),(op110,1580273936),(op111,727991364)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op116,1769247306),(op114,53267661),(op112,1265106945),(op126,1704565147),(op117,1704565146),(op110,1012085557),(op111,585944270)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,1704565147),(op114,461653060),(op112,1997537280),(op116,1280960415),(op126,852282572),(op110,816770799),(op111,603700156)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1331691521),(op117,852282572),(op114,1917635790),(op116,684869925),(op126,426141289),(op110,1917635793),(op111,213070646)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,710235477),(op112,532676607),(op116,659504372),(op110,1420470957),(op111,1420470957)] else []) (by decide +kernel)

theorem rank213 : Rank 7 2 11 9 7 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368130),(op113,4),(op115,1420470956),(op110,4),(op111,1065353216)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676607),(op117,426141287),(op114,1704565146),(op113,4),(op115,1420470954),(op110,2130706431),(op111,7)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,1),(op114,14),(op112,1065353269),(op113,252),(op110,70),(op111,70)] else []) (by decide +kernel)

theorem rank214 : Rank 7 2 11 10 3 1983806 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op117,1704565146),(op112,887794348)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op112,1598029824),(op117,426141287)] else []) (by decide +kernel)

theorem rank215 : Rank 7 2 11 10 5 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op144,1826319800),(op112,1395105405),(op117,1704565146),(op114,1927782012),(op121,1704565149),(op116,1232041135)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,1355245248),(op112,1268277637),(op114,629065708),(op144,304386633),(op117,426141287),(op121,426141284)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,1811100470),(op112,1750223142),(op114,1750223142),(op116,217419024),(op144,1521933167)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op114,1618322267),(op112,126827764),(op121,106535321),(op116,942149103),(op144,202924422)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op112,913159900),(op114,913159900),(op116,1608900776),(op144,811697689)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1369739850),(op114,730527920),(op116,1956771214),(op144,507311055)] else []) (by decide +kernel)

theorem rank216 : Rank 7 2 11 10 6 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op144,1826319800),(op114,730527917),(op112,304386637),(op117,1704565146),(op116,1848061702),(op121,1704565149),(op118,1032015633)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op118,1646586740),(op112,760966581),(op116,1500191264),(op114,1400178514),(op144,304386633),(op117,426141287),(op121,426141284)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,1811100470),(op114,837063235),(op112,38048332),(op116,1924158360),(op118,1021869412),(op144,1521933167)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op116,804450388),(op114,76096659),(op112,1674126483),(op121,106535321),(op118,55079486),(op144,202924422)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op114,1826319795),(op112,1027304889),(op116,1576287922),(op118,1717610288),(op144,811697689)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1141449874),(op114,608773270),(op116,500063755),(op118,156541697),(op144,507311055)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,2130706429),(op112,1598029826),(op116,1978513116),(op118,913159900)] else []) (by decide +kernel)

theorem rank217 : Rank 7 2 11 10 7 1908658 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op126,532676606),(op114,845624142),(op112,1684589770),(op117,1065353217),(op118,309459743),(op116,370971215),(op121,1997537285),(op120,1450275475)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,1532713532),(op116,1759735217),(op114,1711223572),(op112,1085328595),(op118,968964117),(op126,1598029827),(op117,1065353216),(op121,133169148)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,266338309),(op114,625895050),(op112,386190532),(op117,852282575),(op118,943598562),(op116,1502909009),(op120,1814905295),(op126,1065353212)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,2079975328),(op116,1579005657),(op114,1105303946),(op112,1398276101),(op121,1331691519),(op117,426141286),(op120,602431881),(op126,1065353218)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,532676609),(op114,1414922245),(op112,1847721983),(op118,38048329),(op116,1678882525),(op121,1664614402),(op120,413775579),(op126,1864368127)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,139827618),(op117,1065353215),(op114,1857709644),(op118,1811100469),(op116,294874546),(op121,932184062),(op120,24731418),(op126,532676612)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1065353199),(op112,1065353220),(op118,1521933167),(op116,608773263),(op120,3)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,2130706418),(op114,2130706370),(op112,1065353227),(op118,2),(op120,14)] else []) (by decide +kernel)

theorem rank218 : Rank 7 2 11 11 4 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op121,852282568),(op112,415995066),(op119,710235487),(op116,1200153011)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,473973472),(op112,1182034759),(op121,1278423865),(op119,1420470946)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op112,1175693371),(op116,1262117433),(op121,1811100470)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op121,106535321),(op112,1650029208),(op116,1481710647)] else []) (by decide +kernel)

theorem rank219 : Rank 7 2 11 11 5 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op124,304386641),(op112,1161742318),(op119,710235487),(op114,998388158),(op121,852282568),(op116,482670233)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,2104616150),(op112,1501640724),(op114,1558459562),(op124,1826319792),(op119,1420470946),(op121,1278423865)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,1811100470),(op112,30438664),(op114,1969381518),(op116,2082874248),(op124,1217546534)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op114,1545269475),(op112,2120560212),(op121,106535321),(op116,320330695),(op124,304386633)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op112,551700773),(op114,1004475890),(op116,255467353),(op124,152193317)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,2092658104),(op114,547895940),(op116,402225194),(op124,1826319799)] else []) (by decide +kernel)

theorem rank220 : Rank 7 2 11 11 7 1908658 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op129,659339057),(op119,710235487),(op112,1017927120),(op120,539369058),(op116,1159048843),(op114,732907540),(op121,1172929576),(op124,432288532)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op124,622654066),(op116,555232878),(op114,1833656755),(op112,1244647137),(op119,1420470946),(op120,952819489),(op121,242914439),(op129,1145168023)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,900518433),(op114,79814747),(op112,170040101),(op120,690570959),(op116,79814750),(op124,1360320724),(op129,1429724822)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,1464757401),(op116,2040481073),(op114,1294733823),(op112,170618453),(op121,1691725386),(op124,756174392),(op129,390976541)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op112,24291443),(op120,1011812894),(op116,924562007),(op114,315788740),(op121,737418757),(op124,194331532),(op129,1117406304)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1887792011),(op120,839789846),(op116,2016685371),(op114,1955808047),(op121,1148638162),(op124,1404937649),(op129,1610175558)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1093114859),(op112,2050891692),(op120,1828302783),(op116,27761641),(op124,274642009),(op121,1610175548),(op129,589935015)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,97165741),(op114,97165747),(op112,253325013),(op120,6940445),(op124,2026600248),(op121,1374201552),(op129,999419336)] else []) (by decide +kernel)

theorem rank221 : Rank 7 2 11 12 3 1977146 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op122,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op116,913159900),(op122,2130706421)] else []) (by decide +kernel)

theorem rank222 : Rank 7 2 11 12 4 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op122,12),(op116,1187107872),(op121,958817889),(op120,517457272)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,1613249159),(op116,943598562),(op122,2130706421),(op121,1171888544)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,1811100470),(op116,213070643),(op120,1247985197)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op116,1552371830),(op121,106535321),(op120,1714711367)] else []) (by decide +kernel)

theorem rank223 : Rank 7 2 11 12 6 1908658 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op136,91315968),(op116,1674126485),(op112,213070643),(op120,1639339435),(op130,913159941),(op121,1141449879),(op122,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op130,1217546492),(op121,989256554),(op116,1521933164),(op112,2024171112),(op120,1343649572),(op122,2130706421),(op136,334825320)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op121,760966586),(op116,1521933166),(op120,2087222629),(op130,608773270),(op136,913159899)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,866777175),(op116,1217546533),(op112,639211930),(op121,456579949),(op130,1217546532),(op136,1187107871)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op121,1693150648),(op116,722918254),(op120,1059917741),(op130,608773268),(op136,1445836508)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,639211930),(op121,875111570),(op120,863153525),(op116,76096658),(op130,913159897),(op136,1795881139)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op136,1)] else []) (by decide +kernel)

theorem rank224 : Rank 7 2 11 13 3 1939572 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op122,12)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op149,1)] else []) (by decide +kernel)

theorem rank225 : Rank 7 2 11 13 5 1908658 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op138,2130706298),(op130,120),(op135,2130706298),(op122,120),(op137,15)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op137,1775588685),(op112,355117739),(op122,2130706337),(op130,1420470838),(op135,105),(op138,126)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op130,2130706361),(op138,72)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op122,12),(op135,2130706418),(op138,2130706406),(op130,24),(op137,3)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op138,9),(op130,2130706425)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op137,1)] else []) (by decide +kernel)

theorem rank226 : Rank 7 2 12 3 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else []) (by decide +kernel)

theorem rank227 : Rank 7 2 12 4 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else []) (by decide +kernel)

theorem rank228 : Rank 7 2 12 5 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op142,1),(op113,13),(op115,2130706429),(op110,2130706408),(op111,38)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op142,2130706431),(op113,2130706419),(op115,8),(op110,56),(op111,2130706363)] else []) (by decide +kernel)

theorem rank229 : Rank 7 2 12 6 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op113,1),(op115,1420470955),(op111,2)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op142,1),(op113,13),(op115,2130706429),(op110,2130706408),(op111,38)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1),(op142,2130706431),(op113,2130706419),(op115,8),(op110,56),(op111,2130706363)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,5),(op113,30),(op110,10),(op111,10)] else []) (by decide +kernel)

theorem rank230 : Rank 7 2 12 7 7 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op142,1183725796),(op117,1515169019),(op114,615537414),(op112,1864368129),(op115,868065584),(op110,1893961277),(op111,828608055)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,520839350),(op114,1609867083),(op112,799014914),(op142,473490318),(op115,1341555905),(op110,1183725813),(op111,118372562)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1598029824),(op117,94698064),(op114,2036008369),(op142,473490318),(op115,1341555903),(op110,1183725807),(op111,1183725786)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1420470957),(op112,532676617),(op142,1420470952),(op117,710235477),(op115,473490334),(op110,1420471062),(op111,1420470837)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,1065353374),(op142,710235431),(op117,1420470946),(op114,710235487),(op115,236745377),(op110,710236936),(op111,710233786)] else []) (by decide +kernel)

theorem rank231 : Rank 7 2 12 8 6 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,695016146),(op112,532676608),(op115,1420470955),(op110,532676608),(op111,532676610)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,852282573),(op114,1278423860),(op112,1864368129),(op118,649358151),(op115,1420470956),(op110,3),(op111,1065353215)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,532676606),(op117,426141287),(op114,1704565146),(op118,649358151),(op115,1420470954),(op110,2130706430),(op111,6)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1),(op112,1065353214),(op118,1674126483),(op110,1065353219),(op111,1065353219)] else []) (by decide +kernel)

theorem rank232 : Rank 7 2 12 8 7 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op126,701071149),(op114,1897016050),(op112,962254518),(op117,1663325667),(op115,1099719449),(op110,2020734488),(op111,1347156327)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op117,1113465942),(op114,343662328),(op112,1451973336),(op126,673578163),(op115,137464932),(op110,1690818657),(op111,61859217)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,120281813),(op117,687324656),(op114,769803614),(op126,673578163),(op115,137464930),(op110,1690818651),(op111,1127212441)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1512114243),(op112,1168451916),(op126,1855776573),(op117,893522051),(op115,1030986985),(op110,962254526),(op111,2061973966)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op118,1),(op112,1443381828),(op126,412394826),(op114,1993241491),(op117,1855776549),(op115,1649579192),(op110,687324731),(op111,1168451860)] else []) (by decide +kernel)

theorem rank233 : Rank 7 2 12 9 5 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op114,1207400312),(op112,1775588694),(op115,1420470955),(op110,1420470955),(op111,1420470957)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op126,213070643),(op112,1464860673),(op114,772381082),(op115,1065353217),(op110,2024171113),(op111,106535320)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1331691519),(op126,1704565147),(op114,159802982),(op115,2130706432),(op110,213070642),(op111,1917635795)] else []) (by decide +kernel)

theorem rank234 : Rank 7 2 12 9 7 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,1737540365),(op116,393166068),(op114,1242912086),(op112,665845760),(op115,1420470955),(op110,1154132651),(op111,1154132653)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op126,213070643),(op114,519359694),(op112,1781137408),(op118,99876864),(op116,2030829569),(op115,1065353217),(op110,2057463402),(op111,139827609)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,166461439),(op126,1704565147),(op114,1091987046),(op118,1474372755),(op116,656333678),(op115,2130706432),(op110,1211839282),(op111,785698002)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1065353220),(op112,799014908),(op118,989256558),(op116,1141449875),(op110,532676612),(op111,532676612)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,1065353219),(op114,35),(op112,532676582),(op118,1065353215),(op110,1065353234),(op111,1065353234)] else []) (by decide +kernel)

theorem rank235 : Rank 7 2 12 10 4 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op114,923306121),(op115,1420470955),(op110,710235477),(op111,710235479)] else []) (by decide +kernel)

theorem rank236 : Rank 7 2 12 10 6 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,786332136),(op116,558042161),(op114,1420470955),(op115,1420470955),(op110,177558869),(op111,177558871)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op126,213070643),(op114,1473738616),(op116,2098999492),(op118,1337398770),(op115,1065353217),(op110,403946430),(op111,617017070)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op116,266338304),(op126,1704565147),(op118,3804833),(op114,2024171109),(op115,2130706432),(op110,612578097),(op111,186436817)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1420470953),(op116,1319008744),(op118,456579950),(op110,1775588695),(op111,1775588695)] else []) (by decide +kernel)

theorem rank237 : Rank 7 2 12 10 7 2071650 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op115,1),(op110,3),(op111,2130706430)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,1737540365),(op116,393166068),(op114,1242912086),(op112,665845760),(op115,1420470955),(op110,1154132651),(op111,1154132653)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op121,1731198976),(op114,1420470958),(op112,33292285),(op118,1905587152),(op116,225119281),(op115,1953147564),(op110,2013390755),(op111,948037536)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op112,1531445252),(op121,799014914),(op114,1420470951),(op118,2124365045),(op116,6341388),(op115,355117738),(op110,1299984576),(op111,1299984581)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1065353220),(op112,799014908),(op118,989256558),(op116,1141449875),(op110,532676612),(op111,532676612)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,1065353219),(op114,35),(op112,532676582),(op118,1065353215),(op110,1065353234),(op111,1065353234)] else []) (by decide +kernel)

theorem rank238 : Rank 7 2 12 11 3 2113248 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op126,2130706432),(op114,745747251)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op114,745747252),(op126,1)] else []) (by decide +kernel)

theorem rank239 : Rank 7 2 12 11 5 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op147,1384959186),(op114,1340569470),(op124,1623395378),(op118,1376503997),(op126,2130706432),(op120,1145677468)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,1695264443),(op114,1429348895),(op118,1038296627),(op147,745747247),(op124,507311055),(op126,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op114,1864368131),(op124,1),(op118,329752186),(op120,177558870),(op147,404834225)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,1127921580),(op114,1899879903),(op124,1420470955),(op120,295931449),(op147,575290736)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op124,152193317),(op114,1651297486),(op118,1344374297),(op120,126827764)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op124,1826319799),(op120,456579950),(op114,745747252),(op118,2039390443)] else []) (by decide +kernel)

theorem rank240 : Rank 7 2 12 11 6 2071650 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op126,1704565147),(op114,239704470),(op118,821843910),(op124,304386634),(op120,570724937),(op110,593553936),(op111,167412650)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,1078035993),(op114,452775118),(op118,1207400312),(op126,852282573),(op124,1319008744),(op110,1324081855),(op111,45657995)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op124,152193317),(op114,639211928),(op118,1105938101),(op120,1319008744),(op110,684869926),(op111,684869926)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op118,1765442473),(op124,1826319799),(op114,852282575),(op120,1826319800),(op110,152193316),(op111,152193316)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1065353215),(op118,1014622111),(op120,1319008744),(op110,304386634),(op111,304386634)] else []) (by decide +kernel)

theorem rank241 : Rank 7 2 12 11 7 2040736 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op111,1)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op110,1)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op126,1704565147),(op114,2104072614),(op118,1255594862),(op116,2054609779),(op124,304386634),(op120,646821591),(op110,631602263),(op111,205460977)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,1255594864),(op116,1953147562),(op114,896672286),(op118,1864368129),(op126,852282573),(op124,1319008744),(op110,347508074),(op111,1199790647)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op124,152193317),(op116,202924424),(op114,1349447412),(op118,659504372),(op120,1116084320),(op110,583407714),(op111,583407714)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op118,608773267),(op116,913159895),(op114,852282558),(op124,1826319799),(op120,913159905),(op110,760966585),(op111,760966585)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op114,1775588686),(op118,811697689),(op116,2029244220),(op120,1420470957),(op110,1420470957),(op111,1420470957)] else
    if e.2.1 = 0 ∧ e.2.2 = 0 then [(op116,2130706423),(op114,2130706398),(op118,1),(op120,10),(op110,5),(op111,5)] else []) (by decide +kernel)

theorem rank242 : Rank 7 2 12 12 4 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op130,24),(op122,12),(op114,1757832807),(op120,1598029824)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,1065353217),(op114,319605965),(op130,2130706409),(op122,2130706421)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op130,2130706425)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op130,1420470958),(op114,905550234),(op120,887794347)] else []) (by decide +kernel)

theorem rank243 : Rank 7 2 12 12 5 2071650 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op130,24),(op122,12),(op114,319605963),(op118,365263960),(op124,1826319804),(op120,456579949)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,253655529),(op114,319605969),(op118,2049536664),(op130,2130706409),(op122,2130706421),(op124,304386629)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op124,1217546536),(op114,426141290),(op118,101462211),(op120,1014622112),(op130,2130706425)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op118,1914253716),(op114,248582417),(op124,1014622110),(op120,727145846),(op130,1420470958)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op114,1651297486),(op118,1344374297),(op124,152193317),(op120,126827764)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op124,1826319799),(op120,456579950),(op114,745747252),(op118,2039390443)] else []) (by decide +kernel)

theorem rank244 : Rank 7 2 12 12 6 2040736 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op136,426141286),(op114,319605963),(op118,365263960),(op120,456579949),(op130,24),(op122,12),(op124,1826319804)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op130,2130706409),(op122,2130706421),(op118,2049536664),(op120,253655529),(op114,319605969),(op124,304386629),(op136,2)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op124,1217546536),(op114,426141290),(op118,101462211),(op120,1014622112),(op130,2130706425),(op136,426141299)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,727145846),(op114,248582417),(op118,1914253716),(op124,1014622110),(op130,1420470958),(op136,1420470952)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op118,1344374297),(op120,126827764),(op114,1651297486),(op124,152193317),(op136,1384959183)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op118,2039390443),(op120,456579950),(op114,745747252),(op124,1826319799),(op136,639211929)] else
    if e.2.1 = 1 ∧ e.2.2 = 0 then [(op136,1)] else []) (by decide +kernel)

theorem rank245 : Rank 7 2 12 13 3 2109224 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op135,15)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op120,710235478),(op135,2130706418)] else []) (by decide +kernel)

theorem rank246 : Rank 7 2 12 13 4 2071650 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op138,30),(op135,15),(op120,507311055),(op124,1319008749)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op124,1521933165),(op138,2130706403),(op135,2130706418),(op120,1623395378)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op138,2130706424)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op138,3),(op120,1116084322),(op124,1623395378)] else []) (by decide +kernel)

theorem rank247 : Rank 7 2 12 13 5 2040736 :=
  ranked (W:=fun e =>
    if e.2.1 = 2 ∧ e.2.2 = 1 then [(op147,1752506035),(op114,1278423860),(op124,1103401556),(op120,164876093),(op135,15),(op138,532676618)] else
    if e.2.1 = 0 ∧ e.2.2 = 2 then [(op138,1171888541),(op124,388092944),(op114,1193195602),(op120,900477123),(op135,2130706418),(op147,944968313)] else
    if e.2.1 = 3 ∧ e.2.2 = 0 then [(op124,418531619),(op120,38048329),(op138,1598029836),(op147,378200398)] else
    if e.2.1 = 1 ∧ e.2.2 = 1 then [(op120,1610712601),(op114,1683258082),(op124,601163600),(op138,2024171113),(op147,1537304691)] else
    if e.2.1 = 2 ∧ e.2.2 = 0 then [(op124,1940464787),(op120,951208229),(op138,1598029827),(op147,1699238381)] else
    if e.2.1 = 0 ∧ e.2.2 = 1 then [(op138,213070646),(op114,1747179275),(op120,1445836508),(op147,1186803484),(op124,1841539130)] else []) (by decide +kernel)

/- Aggregation over summit degrees. -/
def award0 : Award :=
  ⟨⟨6,1,7,9,1,0,1360990⟩, approve (L:=
    [⟨3,3,1360990,rank0⟩,
     ⟨4,4,1360990,rank1⟩,
     ⟨5,5,1360990,rank2⟩,
     ⟨6,6,1360990,rank3⟩,
     ⟨7,6,1360990,rank4⟩]) (by decide +kernel)⟩

def award1 : Award :=
  ⟨⟨6,1,7,9,2,0,1360990⟩, approve (L:=
    [⟨3,3,1360990,rank0⟩,
     ⟨4,4,1360990,rank1⟩,
     ⟨5,5,1360990,rank2⟩,
     ⟨6,6,1360990,rank3⟩,
     ⟨7,6,1360990,rank4⟩,
     ⟨8,6,1360990,rank5⟩]) (by decide +kernel)⟩

def award2 : Award :=
  ⟨⟨6,1,7,9,3,0,1360990⟩, approve (L:=
    [⟨3,3,1360990,rank0⟩,
     ⟨4,4,1360990,rank1⟩,
     ⟨5,5,1360990,rank2⟩,
     ⟨6,6,1360990,rank3⟩,
     ⟨7,6,1360990,rank4⟩,
     ⟨8,6,1360990,rank5⟩,
     ⟨9,5,1360990,rank6⟩]) (by decide +kernel)⟩

def award3 : Award :=
  ⟨⟨6,1,7,9,5,0,1360990⟩, approve (L:=
    [⟨3,3,1360990,rank0⟩,
     ⟨4,4,1360990,rank1⟩,
     ⟨5,5,1360990,rank2⟩,
     ⟨6,6,1360990,rank3⟩,
     ⟨7,6,1360990,rank4⟩,
     ⟨8,6,1360990,rank5⟩,
     ⟨9,5,1360990,rank6⟩]) (by decide +kernel)⟩

def award4 : Award :=
  ⟨⟨6,1,8,8,6,0,1539314⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩]) (by decide +kernel)⟩

def award5 : Award :=
  ⟨⟨6,1,8,9,0,0,1539314⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩]) (by decide +kernel)⟩

def award6 : Award :=
  ⟨⟨6,1,8,9,1,0,1539314⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩]) (by decide +kernel)⟩

def award7 : Award :=
  ⟨⟨6,1,8,9,2,0,1539314⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩]) (by decide +kernel)⟩

def award8 : Award :=
  ⟨⟨6,1,8,9,3,0,1539314⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩,
     ⟨9,3,1539314,rank13⟩]) (by decide +kernel)⟩

def award9 : Award :=
  ⟨⟨6,1,8,9,4,0,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩,
     ⟨9,6,1497092,rank14⟩]) (by decide +kernel)⟩

def award10 : Award :=
  ⟨⟨6,1,8,9,5,0,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩,
     ⟨9,6,1497092,rank14⟩]) (by decide +kernel)⟩

def award11 : Award :=
  ⟨⟨6,1,8,9,6,0,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨4,4,1539314,rank8⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨6,6,1539314,rank10⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨8,6,1539314,rank12⟩,
     ⟨9,6,1497092,rank14⟩]) (by decide +kernel)⟩

def award12 : Award :=
  ⟨⟨6,1,8,12,3,2,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨9,6,1497092,rank14⟩,
     ⟨11,6,1497092,rank15⟩]) (by decide +kernel)⟩

def award13 : Award :=
  ⟨⟨6,1,8,12,4,2,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨9,6,1497092,rank14⟩,
     ⟨11,6,1497092,rank15⟩]) (by decide +kernel)⟩

def award14 : Award :=
  ⟨⟨6,1,8,12,5,2,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨9,6,1497092,rank14⟩,
     ⟨11,6,1497092,rank15⟩]) (by decide +kernel)⟩

def award15 : Award :=
  ⟨⟨6,1,8,13,2,2,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨9,6,1497092,rank14⟩,
     ⟨11,6,1497092,rank15⟩]) (by decide +kernel)⟩

def award16 : Award :=
  ⟨⟨6,1,8,13,3,2,1497092⟩, approve (L:=
    [⟨3,3,1539314,rank7⟩,
     ⟨5,5,1539314,rank9⟩,
     ⟨7,6,1539314,rank11⟩,
     ⟨9,6,1497092,rank14⟩,
     ⟨11,6,1497092,rank15⟩]) (by decide +kernel)⟩

def award17 : Award :=
  ⟨⟨6,1,9,8,6,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩]) (by decide +kernel)⟩

def award18 : Award :=
  ⟨⟨6,1,9,9,1,0,1717638⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,4,1717638,rank19⟩,
     ⟨7,3,1717638,rank21⟩]) (by decide +kernel)⟩

def award19 : Award :=
  ⟨⟨6,1,9,9,2,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩]) (by decide +kernel)⟩

def award20 : Award :=
  ⟨⟨6,1,9,9,3,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨9,6,1710978,rank24⟩]) (by decide +kernel)⟩

def award21 : Award :=
  ⟨⟨6,1,9,9,4,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨9,6,1710978,rank24⟩]) (by decide +kernel)⟩

def award22 : Award :=
  ⟨⟨6,1,9,9,5,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨9,6,1710978,rank24⟩]) (by decide +kernel)⟩

def award23 : Award :=
  ⟨⟨6,1,9,9,6,0,1673404⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨4,4,1717638,rank17⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨9,6,1710978,rank24⟩]) (by decide +kernel)⟩

def award24 : Award :=
  ⟨⟨6,1,9,11,2,1,1673404⟩, approve (L:=
    [⟨4,4,1717638,rank17⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨10,3,1673404,rank25⟩]) (by decide +kernel)⟩

def award25 : Award :=
  ⟨⟨6,1,9,11,3,1,1629170⟩, approve (L:=
    [⟨4,4,1717638,rank17⟩,
     ⟨6,6,1673404,rank20⟩,
     ⟨8,6,1673404,rank23⟩,
     ⟨10,4,1629170,rank26⟩]) (by decide +kernel)⟩

def award26 : Award :=
  ⟨⟨6,1,9,12,3,2,1710978⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨9,6,1710978,rank24⟩,
     ⟨11,6,1710978,rank27⟩]) (by decide +kernel)⟩

def award27 : Award :=
  ⟨⟨6,1,9,12,4,2,1710978⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨9,6,1710978,rank24⟩,
     ⟨11,6,1710978,rank27⟩]) (by decide +kernel)⟩

def award28 : Award :=
  ⟨⟨6,1,9,12,5,2,1710978⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨9,6,1710978,rank24⟩,
     ⟨11,6,1710978,rank27⟩]) (by decide +kernel)⟩

def award29 : Award :=
  ⟨⟨6,1,9,13,2,2,1710978⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨9,6,1710978,rank24⟩,
     ⟨11,6,1710978,rank27⟩]) (by decide +kernel)⟩

def award30 : Award :=
  ⟨⟨6,1,9,13,3,2,1710978⟩, approve (L:=
    [⟨3,3,1717638,rank16⟩,
     ⟨5,5,1717638,rank18⟩,
     ⟨7,6,1710978,rank22⟩,
     ⟨9,6,1710978,rank24⟩,
     ⟨11,6,1710978,rank27⟩]) (by decide +kernel)⟩

def award31 : Award :=
  ⟨⟨6,1,10,9,0,0,1979782⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨4,4,1979782,rank29⟩,
     ⟨5,4,1979782,rank30⟩,
     ⟨6,3,1979782,rank32⟩]) (by decide +kernel)⟩

def award32 : Award :=
  ⟨⟨6,1,10,9,3,0,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨4,4,1979782,rank29⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨9,6,1805482,rank36⟩]) (by decide +kernel)⟩

def award33 : Award :=
  ⟨⟨6,1,10,9,4,0,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨4,4,1979782,rank29⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨9,6,1805482,rank36⟩]) (by decide +kernel)⟩

def award34 : Award :=
  ⟨⟨6,1,10,9,5,0,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨4,4,1979782,rank29⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨9,6,1805482,rank36⟩]) (by decide +kernel)⟩

def award35 : Award :=
  ⟨⟨6,1,10,9,6,0,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨4,4,1979782,rank29⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨9,6,1805482,rank36⟩]) (by decide +kernel)⟩

def award36 : Award :=
  ⟨⟨6,1,10,11,2,1,1843056⟩, approve (L:=
    [⟨4,4,1979782,rank29⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨10,5,1843056,rank37⟩]) (by decide +kernel)⟩

def award37 : Award :=
  ⟨⟨6,1,10,11,3,1,1843056⟩, approve (L:=
    [⟨4,4,1979782,rank29⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨10,5,1843056,rank37⟩]) (by decide +kernel)⟩

def award38 : Award :=
  ⟨⟨6,1,10,12,3,1,1843056⟩, approve (L:=
    [⟨4,4,1979782,rank29⟩,
     ⟨6,6,1843056,rank33⟩,
     ⟨8,6,1843056,rank35⟩,
     ⟨10,5,1843056,rank37⟩,
     ⟨12,3,1843056,rank40⟩]) (by decide +kernel)⟩

def award39 : Award :=
  ⟨⟨6,1,10,12,3,2,1761248⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,6,1761248,rank39⟩]) (by decide +kernel)⟩

def award40 : Award :=
  ⟨⟨6,1,10,12,4,2,1761248⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,6,1761248,rank39⟩]) (by decide +kernel)⟩

def award41 : Award :=
  ⟨⟨6,1,10,12,5,2,1761248⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,6,1761248,rank39⟩]) (by decide +kernel)⟩

def award42 : Award :=
  ⟨⟨6,1,10,13,0,2,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩]) (by decide +kernel)⟩

def award43 : Award :=
  ⟨⟨6,1,10,13,1,2,1805482⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,3,1805482,rank38⟩]) (by decide +kernel)⟩

def award44 : Award :=
  ⟨⟨6,1,10,13,2,2,1761248⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,6,1761248,rank39⟩]) (by decide +kernel)⟩

def award45 : Award :=
  ⟨⟨6,1,10,13,3,2,1761248⟩, approve (L:=
    [⟨3,3,1979782,rank28⟩,
     ⟨5,5,1805482,rank31⟩,
     ⟨7,6,1805482,rank34⟩,
     ⟨9,6,1805482,rank36⟩,
     ⟨11,6,1761248,rank39⟩,
     ⟨13,3,1761248,rank41⟩]) (by decide +kernel)⟩

def award46 : Award :=
  ⟨⟨6,1,11,8,6,0,2074286⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨8,6,2074286,rank52⟩]) (by decide +kernel)⟩

def award47 : Award :=
  ⟨⟨6,1,11,9,0,0,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,4,2113248,rank45⟩]) (by decide +kernel)⟩

def award48 : Award :=
  ⟨⟨6,1,11,9,1,0,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,4,2113248,rank45⟩,
     ⟨7,3,2113248,rank48⟩]) (by decide +kernel)⟩

def award49 : Award :=
  ⟨⟨6,1,11,9,2,0,2105200⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,5,2105200,rank46⟩,
     ⟨7,4,2105200,rank49⟩,
     ⟨8,3,2105200,rank51⟩]) (by decide +kernel)⟩

def award50 : Award :=
  ⟨⟨6,1,11,9,3,0,2021380⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨9,3,2021380,rank53⟩]) (by decide +kernel)⟩

def award51 : Award :=
  ⟨⟨6,1,11,9,4,0,1990466⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨9,6,1990466,rank54⟩]) (by decide +kernel)⟩

def award52 : Award :=
  ⟨⟨6,1,11,9,5,0,1990466⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨9,6,1990466,rank54⟩]) (by decide +kernel)⟩

def award53 : Award :=
  ⟨⟨6,1,11,9,6,0,1990466⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨4,4,2113248,rank43⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨9,6,1990466,rank54⟩]) (by decide +kernel)⟩

def award54 : Award :=
  ⟨⟨6,1,11,11,2,1,1937560⟩, approve (L:=
    [⟨4,4,2113248,rank43⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨10,5,1937560,rank55⟩]) (by decide +kernel)⟩

def award55 : Award :=
  ⟨⟨6,1,11,11,3,1,1937560⟩, approve (L:=
    [⟨4,4,2113248,rank43⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨10,5,1937560,rank55⟩]) (by decide +kernel)⟩

def award56 : Award :=
  ⟨⟨6,1,11,12,3,1,1937560⟩, approve (L:=
    [⟨4,4,2113248,rank43⟩,
     ⟨6,6,2074286,rank47⟩,
     ⟨8,6,2074286,rank52⟩,
     ⟨10,5,1937560,rank55⟩,
     ⟨12,3,1937560,rank57⟩]) (by decide +kernel)⟩

def award57 : Award :=
  ⟨⟨6,1,11,12,3,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩]) (by decide +kernel)⟩

def award58 : Award :=
  ⟨⟨6,1,11,12,4,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩]) (by decide +kernel)⟩

def award59 : Award :=
  ⟨⟨6,1,11,12,5,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩]) (by decide +kernel)⟩

def award60 : Award :=
  ⟨⟨6,1,11,13,0,2,1990466⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩]) (by decide +kernel)⟩

def award61 : Award :=
  ⟨⟨6,1,11,13,1,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩]) (by decide +kernel)⟩

def award62 : Award :=
  ⟨⟨6,1,11,13,2,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩]) (by decide +kernel)⟩

def award63 : Award :=
  ⟨⟨6,1,11,13,3,2,1977146⟩, approve (L:=
    [⟨3,3,2113248,rank42⟩,
     ⟨5,5,2113248,rank44⟩,
     ⟨7,6,2074286,rank50⟩,
     ⟨9,6,1990466,rank54⟩,
     ⟨11,6,1977146,rank56⟩,
     ⟨13,3,1977146,rank58⟩]) (by decide +kernel)⟩

def award64 : Award :=
  ⟨⟨6,1,12,11,2,1,2113248⟩, approve (L:=
    [⟨4,4,2113248,rank60⟩,
     ⟨6,6,2113248,rank62⟩,
     ⟨8,6,2113248,rank64⟩,
     ⟨10,4,2113248,rank67⟩]) (by decide +kernel)⟩

def award65 : Award :=
  ⟨⟨6,1,12,11,3,1,2113248⟩, approve (L:=
    [⟨4,4,2113248,rank60⟩,
     ⟨6,6,2113248,rank62⟩,
     ⟨8,6,2113248,rank64⟩,
     ⟨10,4,2113248,rank67⟩]) (by decide +kernel)⟩

def award66 : Award :=
  ⟨⟨6,1,12,12,3,1,2109224⟩, approve (L:=
    [⟨4,4,2113248,rank60⟩,
     ⟨6,6,2113248,rank62⟩,
     ⟨8,6,2113248,rank64⟩,
     ⟨10,5,2109224,rank68⟩,
     ⟨12,3,2109224,rank70⟩]) (by decide +kernel)⟩

def award67 : Award :=
  ⟨⟨6,1,12,12,3,2,2084970⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩]) (by decide +kernel)⟩

def award68 : Award :=
  ⟨⟨6,1,12,12,4,2,2084970⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩]) (by decide +kernel)⟩

def award69 : Award :=
  ⟨⟨6,1,12,12,5,2,2084970⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩]) (by decide +kernel)⟩

def award70 : Award :=
  ⟨⟨6,1,12,13,0,2,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,4,2113248,rank65⟩]) (by decide +kernel)⟩

def award71 : Award :=
  ⟨⟨6,1,12,13,1,2,2084970⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩]) (by decide +kernel)⟩

def award72 : Award :=
  ⟨⟨6,1,12,13,2,2,2084970⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩]) (by decide +kernel)⟩

def award73 : Award :=
  ⟨⟨6,1,12,13,3,2,2071650⟩, approve (L:=
    [⟨3,3,2113248,rank59⟩,
     ⟨5,5,2113248,rank61⟩,
     ⟨7,6,2113248,rank63⟩,
     ⟨9,6,2084970,rank66⟩,
     ⟨11,6,2084970,rank69⟩,
     ⟨13,3,2071650,rank71⟩]) (by decide +kernel)⟩

def award74 : Award :=
  ⟨⟨6,2,8,11,1,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩]) (by decide +kernel)⟩

def award75 : Award :=
  ⟨⟨6,2,8,11,2,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩,
     ⟨11,6,1466178,rank81⟩]) (by decide +kernel)⟩

def award76 : Award :=
  ⟨⟨6,2,8,11,3,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩,
     ⟨11,6,1466178,rank81⟩]) (by decide +kernel)⟩

def award77 : Award :=
  ⟨⟨6,2,8,11,4,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩,
     ⟨11,6,1466178,rank81⟩]) (by decide +kernel)⟩

def award78 : Award :=
  ⟨⟨6,2,8,13,3,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩,
     ⟨11,6,1466178,rank81⟩]) (by decide +kernel)⟩

def award79 : Award :=
  ⟨⟨6,2,8,13,4,0,1466178⟩, approve (L:=
    [⟨2,2,1466178,rank72⟩,
     ⟨3,3,1466178,rank73⟩,
     ⟨4,4,1466178,rank74⟩,
     ⟨5,5,1466178,rank75⟩,
     ⟨6,6,1466178,rank76⟩,
     ⟨7,6,1466178,rank77⟩,
     ⟨8,6,1466178,rank78⟩,
     ⟨9,6,1466178,rank79⟩,
     ⟨10,6,1466178,rank80⟩,
     ⟨11,6,1466178,rank81⟩]) (by decide +kernel)⟩

def award80 : Award :=
  ⟨⟨6,2,9,11,1,0,1673404⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,5,1673404,rank87⟩,
     ⟨8,4,1673404,rank89⟩,
     ⟨9,3,1673404,rank91⟩,
     ⟨10,2,1673404,rank93⟩]) (by decide +kernel)⟩

def award81 : Award :=
  ⟨⟨6,2,9,11,2,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩]) (by decide +kernel)⟩

def award82 : Award :=
  ⟨⟨6,2,9,11,3,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩]) (by decide +kernel)⟩

def award83 : Award :=
  ⟨⟨6,2,9,11,4,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩]) (by decide +kernel)⟩

def award84 : Award :=
  ⟨⟨6,2,9,12,2,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩,
     ⟨12,5,1598256,rank96⟩]) (by decide +kernel)⟩

def award85 : Award :=
  ⟨⟨6,2,9,12,3,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩,
     ⟨12,5,1598256,rank96⟩]) (by decide +kernel)⟩

def award86 : Award :=
  ⟨⟨6,2,9,12,4,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩,
     ⟨12,5,1598256,rank96⟩]) (by decide +kernel)⟩

def award87 : Award :=
  ⟨⟨6,2,9,13,3,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩,
     ⟨12,5,1598256,rank96⟩]) (by decide +kernel)⟩

def award88 : Award :=
  ⟨⟨6,2,9,13,4,0,1598256⟩, approve (L:=
    [⟨2,2,1673404,rank82⟩,
     ⟨3,3,1673404,rank83⟩,
     ⟨4,4,1673404,rank84⟩,
     ⟨5,5,1673404,rank85⟩,
     ⟨6,6,1673404,rank86⟩,
     ⟨7,6,1598256,rank88⟩,
     ⟨8,6,1598256,rank90⟩,
     ⟨9,6,1598256,rank92⟩,
     ⟨10,6,1598256,rank94⟩,
     ⟨11,6,1598256,rank95⟩,
     ⟨12,5,1598256,rank96⟩]) (by decide +kernel)⟩

def award89 : Award :=
  ⟨⟨6,2,10,11,1,0,1805482⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,5,1805482,rank103⟩,
     ⟨9,4,1805482,rank105⟩,
     ⟨10,3,1805482,rank108⟩]) (by decide +kernel)⟩

def award90 : Award :=
  ⟨⟨6,2,10,11,2,0,1805482⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,5,1805482,rank103⟩,
     ⟨9,4,1805482,rank105⟩,
     ⟨10,3,1805482,rank108⟩,
     ⟨11,2,1805482,rank111⟩]) (by decide +kernel)⟩

def award91 : Award :=
  ⟨⟨6,2,10,11,3,0,1761248⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,5,1761248,rank106⟩,
     ⟨10,4,1761248,rank109⟩,
     ⟨11,3,1761248,rank112⟩]) (by decide +kernel)⟩

def award92 : Award :=
  ⟨⟨6,2,10,11,4,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,6,1730334,rank107⟩,
     ⟨10,6,1730334,rank110⟩,
     ⟨11,6,1730334,rank113⟩]) (by decide +kernel)⟩

def award93 : Award :=
  ⟨⟨6,2,10,12,2,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,5,1761248,rank106⟩,
     ⟨10,4,1761248,rank109⟩,
     ⟨11,3,1761248,rank112⟩,
     ⟨12,5,1730334,rank114⟩]) (by decide +kernel)⟩

def award94 : Award :=
  ⟨⟨6,2,10,12,3,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,6,1730334,rank107⟩,
     ⟨10,6,1730334,rank110⟩,
     ⟨11,6,1730334,rank113⟩,
     ⟨12,5,1730334,rank114⟩]) (by decide +kernel)⟩

def award95 : Award :=
  ⟨⟨6,2,10,12,4,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,6,1730334,rank107⟩,
     ⟨10,6,1730334,rank110⟩,
     ⟨11,6,1730334,rank113⟩,
     ⟨12,5,1730334,rank114⟩]) (by decide +kernel)⟩

def award96 : Award :=
  ⟨⟨6,2,10,13,3,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,6,1730334,rank107⟩,
     ⟨10,6,1730334,rank110⟩,
     ⟨11,6,1730334,rank113⟩,
     ⟨12,5,1730334,rank114⟩,
     ⟨13,4,1730334,rank115⟩]) (by decide +kernel)⟩

def award97 : Award :=
  ⟨⟨6,2,10,13,4,0,1730334⟩, approve (L:=
    [⟨2,2,1805482,rank97⟩,
     ⟨3,3,1805482,rank98⟩,
     ⟨4,4,1805482,rank99⟩,
     ⟨5,5,1805482,rank100⟩,
     ⟨6,6,1805482,rank101⟩,
     ⟨7,6,1805482,rank102⟩,
     ⟨8,6,1761248,rank104⟩,
     ⟨9,6,1730334,rank107⟩,
     ⟨10,6,1730334,rank110⟩,
     ⟨11,6,1730334,rank113⟩,
     ⟨12,5,1730334,rank114⟩,
     ⟨13,4,1730334,rank115⟩]) (by decide +kernel)⟩

def award98 : Award :=
  ⟨⟨6,2,11,11,1,0,2021380⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,5,2021380,rank121⟩,
     ⟨8,4,2021380,rank123⟩,
     ⟨9,3,2021380,rank125⟩,
     ⟨10,2,2021380,rank127⟩]) (by decide +kernel)⟩

def award99 : Award :=
  ⟨⟨6,2,11,11,2,0,1937560⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,5,1937560,rank128⟩,
     ⟨11,4,1937560,rank130⟩]) (by decide +kernel)⟩

def award100 : Award :=
  ⟨⟨6,2,11,11,3,0,1937560⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,5,1937560,rank128⟩,
     ⟨11,4,1937560,rank130⟩]) (by decide +kernel)⟩

def award101 : Award :=
  ⟨⟨6,2,11,11,4,0,1937560⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,5,1937560,rank128⟩,
     ⟨11,4,1937560,rank130⟩]) (by decide +kernel)⟩

def award102 : Award :=
  ⟨⟨6,2,11,12,2,0,1937560⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,5,1937560,rank128⟩,
     ⟨11,4,1937560,rank130⟩,
     ⟨12,2,1937560,rank132⟩]) (by decide +kernel)⟩

def award103 : Award :=
  ⟨⟨6,2,11,12,3,0,1893326⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,5,1937560,rank128⟩,
     ⟨11,4,1937560,rank130⟩,
     ⟨12,3,1893326,rank133⟩]) (by decide +kernel)⟩

def award104 : Award :=
  ⟨⟨6,2,11,12,4,0,1869072⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,6,1869072,rank129⟩,
     ⟨11,6,1869072,rank131⟩,
     ⟨12,5,1869072,rank134⟩]) (by decide +kernel)⟩

def award105 : Award :=
  ⟨⟨6,2,11,13,3,0,1869072⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,6,1869072,rank129⟩,
     ⟨11,6,1869072,rank131⟩,
     ⟨12,5,1869072,rank134⟩,
     ⟨13,4,1869072,rank135⟩]) (by decide +kernel)⟩

def award106 : Award :=
  ⟨⟨6,2,11,13,4,0,1869072⟩, approve (L:=
    [⟨2,2,2021380,rank116⟩,
     ⟨3,3,2021380,rank117⟩,
     ⟨4,4,2021380,rank118⟩,
     ⟨5,5,2021380,rank119⟩,
     ⟨6,6,2021380,rank120⟩,
     ⟨7,6,1937560,rank122⟩,
     ⟨8,6,1937560,rank124⟩,
     ⟨9,6,1937560,rank126⟩,
     ⟨10,6,1869072,rank129⟩,
     ⟨11,6,1869072,rank131⟩,
     ⟨12,5,1869072,rank134⟩,
     ⟨13,4,1869072,rank135⟩]) (by decide +kernel)⟩

def award107 : Award :=
  ⟨⟨6,2,12,11,2,0,2113248⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,5,2113248,rank142⟩,
     ⟨9,4,2113248,rank144⟩,
     ⟨10,3,2113248,rank146⟩,
     ⟨11,2,2113248,rank149⟩]) (by decide +kernel)⟩

def award108 : Award :=
  ⟨⟨6,2,12,11,3,0,2084970⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,5,2084970,rank147⟩,
     ⟨11,4,2084970,rank150⟩]) (by decide +kernel)⟩

def award109 : Award :=
  ⟨⟨6,2,12,11,4,0,2084970⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,5,2084970,rank147⟩,
     ⟨11,4,2084970,rank150⟩]) (by decide +kernel)⟩

def award110 : Award :=
  ⟨⟨6,2,12,12,2,0,2084970⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,5,2084970,rank147⟩,
     ⟨11,4,2084970,rank150⟩,
     ⟨12,3,2084970,rank153⟩]) (by decide +kernel)⟩

def award111 : Award :=
  ⟨⟨6,2,12,12,3,0,2084970⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,5,2084970,rank147⟩,
     ⟨11,4,2084970,rank150⟩,
     ⟨12,3,2084970,rank153⟩]) (by decide +kernel)⟩

def award112 : Award :=
  ⟨⟨6,2,12,12,4,0,2078310⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,6,2078310,rank148⟩,
     ⟨11,5,2078310,rank151⟩,
     ⟨12,4,2078310,rank154⟩]) (by decide +kernel)⟩

def award113 : Award :=
  ⟨⟨6,2,12,13,3,0,2047396⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,6,2078310,rank148⟩,
     ⟨11,5,2078310,rank151⟩,
     ⟨12,4,2078310,rank154⟩,
     ⟨13,3,2047396,rank156⟩]) (by decide +kernel)⟩

def award114 : Award :=
  ⟨⟨6,2,12,13,4,0,2025404⟩, approve (L:=
    [⟨2,2,2113248,rank136⟩,
     ⟨3,3,2113248,rank137⟩,
     ⟨4,4,2113248,rank138⟩,
     ⟨5,5,2113248,rank139⟩,
     ⟨6,6,2113248,rank140⟩,
     ⟨7,6,2113248,rank141⟩,
     ⟨8,6,2084970,rank143⟩,
     ⟨9,6,2084970,rank145⟩,
     ⟨10,6,2078310,rank148⟩,
     ⟨11,6,2025404,rank152⟩,
     ⟨12,5,2025404,rank155⟩,
     ⟨13,4,2025404,rank157⟩]) (by decide +kernel)⟩

def award115 : Award :=
  ⟨⟨7,1,11,14,4,0,1939572⟩, approve (L:=
    [⟨3,3,1939572,rank158⟩,
     ⟨4,4,1939572,rank159⟩,
     ⟨5,5,1939572,rank160⟩,
     ⟨6,6,1939572,rank161⟩,
     ⟨7,7,1939572,rank162⟩,
     ⟨8,7,1939572,rank163⟩,
     ⟨9,7,1939572,rank164⟩,
     ⟨10,7,1939572,rank165⟩,
     ⟨11,7,1939572,rank166⟩,
     ⟨12,6,1939572,rank167⟩,
     ⟨13,5,1939572,rank168⟩,
     ⟨14,4,1939572,rank169⟩]) (by decide +kernel)⟩

def award116 : Award :=
  ⟨⟨7,2,9,12,2,0,1675416⟩, approve (L:=
    [⟨3,3,1675416,rank170⟩,
     ⟨4,4,1675416,rank171⟩,
     ⟨5,5,1675416,rank172⟩,
     ⟨6,6,1675416,rank173⟩,
     ⟨7,7,1675416,rank174⟩,
     ⟨8,6,1675416,rank175⟩,
     ⟨9,5,1675416,rank177⟩,
     ⟨10,4,1675416,rank179⟩,
     ⟨11,3,1675416,rank181⟩]) (by decide +kernel)⟩

def award117 : Award :=
  ⟨⟨7,2,9,12,3,0,1644502⟩, approve (L:=
    [⟨3,3,1675416,rank170⟩,
     ⟨4,4,1675416,rank171⟩,
     ⟨5,5,1675416,rank172⟩,
     ⟨6,6,1675416,rank173⟩,
     ⟨7,7,1675416,rank174⟩,
     ⟨8,7,1644502,rank176⟩,
     ⟨9,7,1644502,rank178⟩,
     ⟨10,6,1644502,rank180⟩,
     ⟨11,5,1644502,rank182⟩,
     ⟨12,4,1644502,rank183⟩]) (by decide +kernel)⟩

def award118 : Award :=
  ⟨⟨7,2,9,12,4,0,1644502⟩, approve (L:=
    [⟨3,3,1675416,rank170⟩,
     ⟨4,4,1675416,rank171⟩,
     ⟨5,5,1675416,rank172⟩,
     ⟨6,6,1675416,rank173⟩,
     ⟨7,7,1675416,rank174⟩,
     ⟨8,7,1644502,rank176⟩,
     ⟨9,7,1644502,rank178⟩,
     ⟨10,6,1644502,rank180⟩,
     ⟨11,5,1644502,rank182⟩,
     ⟨12,4,1644502,rank183⟩]) (by decide +kernel)⟩

def award119 : Award :=
  ⟨⟨7,2,10,12,2,0,1843056⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,6,1843056,rank189⟩,
     ⟨9,5,1843056,rank191⟩,
     ⟨10,4,1843056,rank194⟩,
     ⟨11,3,1843056,rank197⟩]) (by decide +kernel)⟩

def award120 : Award :=
  ⟨⟨7,2,10,12,3,0,1807494⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,6,1807494,rank192⟩,
     ⟨10,5,1807494,rank195⟩,
     ⟨11,4,1807494,rank198⟩,
     ⟨12,3,1807494,rank200⟩]) (by decide +kernel)⟩

def award121 : Award :=
  ⟨⟨7,2,10,12,4,0,1776580⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,7,1776580,rank193⟩,
     ⟨10,7,1776580,rank196⟩,
     ⟨11,7,1776580,rank199⟩,
     ⟨12,6,1776580,rank201⟩]) (by decide +kernel)⟩

def award122 : Award :=
  ⟨⟨7,2,10,13,0,0,1843056⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,6,1843056,rank189⟩,
     ⟨9,5,1843056,rank191⟩,
     ⟨10,4,1843056,rank194⟩]) (by decide +kernel)⟩

def award123 : Award :=
  ⟨⟨7,2,10,13,1,0,1843056⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,6,1843056,rank189⟩,
     ⟨9,5,1843056,rank191⟩,
     ⟨10,4,1843056,rank194⟩,
     ⟨11,3,1843056,rank197⟩]) (by decide +kernel)⟩

def award124 : Award :=
  ⟨⟨7,2,10,13,2,0,1807494⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,6,1807494,rank192⟩,
     ⟨10,5,1807494,rank195⟩,
     ⟨11,4,1807494,rank198⟩,
     ⟨12,3,1807494,rank200⟩]) (by decide +kernel)⟩

def award125 : Award :=
  ⟨⟨7,2,10,13,3,0,1776580⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,7,1776580,rank193⟩,
     ⟨10,7,1776580,rank196⟩,
     ⟨11,7,1776580,rank199⟩,
     ⟨12,6,1776580,rank201⟩,
     ⟨13,5,1776580,rank202⟩]) (by decide +kernel)⟩

def award126 : Award :=
  ⟨⟨7,2,10,13,4,0,1776580⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,7,1776580,rank193⟩,
     ⟨10,7,1776580,rank196⟩,
     ⟨11,7,1776580,rank199⟩,
     ⟨12,6,1776580,rank201⟩,
     ⟨13,5,1776580,rank202⟩]) (by decide +kernel)⟩

def award127 : Award :=
  ⟨⟨7,2,10,13,5,0,1776580⟩, approve (L:=
    [⟨3,3,1843056,rank184⟩,
     ⟨4,4,1843056,rank185⟩,
     ⟨5,5,1843056,rank186⟩,
     ⟨6,6,1843056,rank187⟩,
     ⟨7,7,1843056,rank188⟩,
     ⟨8,7,1807494,rank190⟩,
     ⟨9,7,1776580,rank193⟩,
     ⟨10,7,1776580,rank196⟩,
     ⟨11,7,1776580,rank199⟩,
     ⟨12,6,1776580,rank201⟩,
     ⟨13,5,1776580,rank202⟩]) (by decide +kernel)⟩

def award128 : Award :=
  ⟨⟨7,2,11,12,2,0,1977146⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,6,1977146,rank212⟩,
     ⟨10,5,1977146,rank215⟩,
     ⟨11,4,1977146,rank218⟩]) (by decide +kernel)⟩

def award129 : Award :=
  ⟨⟨7,2,11,12,3,0,1977146⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,6,1977146,rank212⟩,
     ⟨10,5,1977146,rank215⟩,
     ⟨11,4,1977146,rank218⟩,
     ⟨12,3,1977146,rank221⟩]) (by decide +kernel)⟩

def award130 : Award :=
  ⟨⟨7,2,11,12,4,0,1939572⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,7,1939572,rank213⟩,
     ⟨10,6,1939572,rank216⟩,
     ⟨11,5,1939572,rank219⟩,
     ⟨12,4,1939572,rank222⟩]) (by decide +kernel)⟩

def award131 : Award :=
  ⟨⟨7,2,11,13,0,0,1983806⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,6,1983806,rank207⟩,
     ⟨8,5,1983806,rank209⟩,
     ⟨9,4,1983806,rank211⟩,
     ⟨10,3,1983806,rank214⟩]) (by decide +kernel)⟩

def award132 : Award :=
  ⟨⟨7,2,11,13,1,0,1977146⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,6,1977146,rank212⟩,
     ⟨10,5,1977146,rank215⟩,
     ⟨11,4,1977146,rank218⟩]) (by decide +kernel)⟩

def award133 : Award :=
  ⟨⟨7,2,11,13,2,0,1977146⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,6,1977146,rank212⟩,
     ⟨10,5,1977146,rank215⟩,
     ⟨11,4,1977146,rank218⟩,
     ⟨12,3,1977146,rank221⟩]) (by decide +kernel)⟩

def award134 : Award :=
  ⟨⟨7,2,11,13,3,0,1939572⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,7,1939572,rank213⟩,
     ⟨10,6,1939572,rank216⟩,
     ⟨11,5,1939572,rank219⟩,
     ⟨12,4,1939572,rank222⟩,
     ⟨13,3,1939572,rank224⟩]) (by decide +kernel)⟩

def award135 : Award :=
  ⟨⟨7,2,11,13,4,0,1908658⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,7,1939572,rank213⟩,
     ⟨10,7,1908658,rank217⟩,
     ⟨11,7,1908658,rank220⟩,
     ⟨12,6,1908658,rank223⟩,
     ⟨13,5,1908658,rank225⟩]) (by decide +kernel)⟩

def award136 : Award :=
  ⟨⟨7,2,11,13,5,0,1908658⟩, approve (L:=
    [⟨3,3,1983806,rank203⟩,
     ⟨4,4,1983806,rank204⟩,
     ⟨5,5,1983806,rank205⟩,
     ⟨6,6,1983806,rank206⟩,
     ⟨7,7,1977146,rank208⟩,
     ⟨8,7,1977146,rank210⟩,
     ⟨9,7,1939572,rank213⟩,
     ⟨10,7,1908658,rank217⟩,
     ⟨11,7,1908658,rank220⟩,
     ⟨12,6,1908658,rank223⟩,
     ⟨13,5,1908658,rank225⟩]) (by decide +kernel)⟩

def award137 : Award :=
  ⟨⟨7,2,12,12,2,0,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,6,2113248,rank231⟩,
     ⟨9,5,2113248,rank233⟩,
     ⟨10,4,2113248,rank235⟩,
     ⟨11,3,2113248,rank238⟩]) (by decide +kernel)⟩

def award138 : Award :=
  ⟨⟨7,2,12,12,3,0,2109224⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,6,2109224,rank236⟩,
     ⟨11,5,2109224,rank239⟩,
     ⟨12,4,2109224,rank242⟩]) (by decide +kernel)⟩

def award139 : Award :=
  ⟨⟨7,2,12,12,4,0,2109224⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,6,2109224,rank236⟩,
     ⟨11,5,2109224,rank239⟩,
     ⟨12,4,2109224,rank242⟩]) (by decide +kernel)⟩

def award140 : Award :=
  ⟨⟨7,2,12,13,0,0,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,6,2113248,rank231⟩,
     ⟨9,5,2113248,rank233⟩,
     ⟨10,4,2113248,rank235⟩]) (by decide +kernel)⟩

def award141 : Award :=
  ⟨⟨7,2,12,13,1,0,2113248⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,6,2113248,rank231⟩,
     ⟨9,5,2113248,rank233⟩,
     ⟨10,4,2113248,rank235⟩,
     ⟨11,3,2113248,rank238⟩]) (by decide +kernel)⟩

def award142 : Award :=
  ⟨⟨7,2,12,13,2,0,2109224⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,6,2109224,rank236⟩,
     ⟨11,5,2109224,rank239⟩,
     ⟨12,4,2109224,rank242⟩]) (by decide +kernel)⟩

def award143 : Award :=
  ⟨⟨7,2,12,13,3,0,2109224⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,6,2109224,rank236⟩,
     ⟨11,5,2109224,rank239⟩,
     ⟨12,4,2109224,rank242⟩,
     ⟨13,3,2109224,rank245⟩]) (by decide +kernel)⟩

def award144 : Award :=
  ⟨⟨7,2,12,13,4,0,2071650⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,7,2071650,rank237⟩,
     ⟨11,6,2071650,rank240⟩,
     ⟨12,5,2071650,rank243⟩,
     ⟨13,4,2071650,rank246⟩]) (by decide +kernel)⟩

def award145 : Award :=
  ⟨⟨7,2,12,13,5,0,2040736⟩, approve (L:=
    [⟨3,3,2113248,rank226⟩,
     ⟨4,4,2113248,rank227⟩,
     ⟨5,5,2113248,rank228⟩,
     ⟨6,6,2113248,rank229⟩,
     ⟨7,7,2113248,rank230⟩,
     ⟨8,7,2109224,rank232⟩,
     ⟨9,7,2109224,rank234⟩,
     ⟨10,7,2071650,rank237⟩,
     ⟨11,7,2040736,rank241⟩,
     ⟨12,6,2040736,rank244⟩,
     ⟨13,5,2040736,rank247⟩]) (by decide +kernel)⟩

def book6_1_7 : List Award := [award0,award1,award2,award3]
def book6_1_8 : List Award := [award4,award5,award6,award7,award8,award9,award10,award11,award12,award13,award14,award15,award16]
def book6_1_9 : List Award := [award17,award18,award19,award20,award21,award22,award23,award24,award25,award26,award27,award28,award29,award30]
def book6_1_10 : List Award := [award31,award32,award33,award34,award35,award36,award37,award38,award39,award40,award41,award42,award43,award44,award45]
def book6_1_11 : List Award := [award46,award47,award48,award49,award50,award51,award52,award53,award54,award55,award56,award57,award58,award59,award60,award61,award62,award63]
def book6_1_12 : List Award := [award64,award65,award66,award67,award68,award69,award70,award71,award72,award73]
def book6_2_8 : List Award := [award74,award75,award76,award77,award78,award79]
def book6_2_9 : List Award := [award80,award81,award82,award83,award84,award85,award86,award87,award88]
def book6_2_10 : List Award := [award89,award90,award91,award92,award93,award94,award95,award96,award97]
def book6_2_11 : List Award := [award98,award99,award100,award101,award102,award103,award104,award105,award106]
def book6_2_12 : List Award := [award107,award108,award109,award110,award111,award112,award113,award114]
def book7_1_11 : List Award := [award115]
def book7_2_9 : List Award := [award116,award117,award118]
def book7_2_10 : List Award := [award119,award120,award121,award122,award123,award124,award125,award126,award127]
def book7_2_11 : List Award := [award128,award129,award130,award131,award132,award133,award134,award135,award136]
def book7_2_12 : List Award := [award137,award138,award139,award140,award141,award142,award143,award144,award145]

def book (u family m : ℕ) : List Award :=
  if m=7 ∧ u=6 ∧ family=1 then book6_1_7 else
  if m=8 ∧ u=6 ∧ family=1 then book6_1_8 else
  if m=9 ∧ u=6 ∧ family=1 then book6_1_9 else
  if m=10 ∧ u=6 ∧ family=1 then book6_1_10 else
  if m=11 ∧ u=6 ∧ family=1 then book6_1_11 else
  if m=12 ∧ u=6 ∧ family=1 then book6_1_12 else
  if m=8 ∧ u=6 ∧ family=2 then book6_2_8 else
  if m=9 ∧ u=6 ∧ family=2 then book6_2_9 else
  if m=10 ∧ u=6 ∧ family=2 then book6_2_10 else
  if m=11 ∧ u=6 ∧ family=2 then book6_2_11 else
  if m=12 ∧ u=6 ∧ family=2 then book6_2_12 else
  if m=11 ∧ u=7 ∧ family=1 then book7_1_11 else
  if m=9 ∧ u=7 ∧ family=2 then book7_2_9 else
  if m=10 ∧ u=7 ∧ family=2 then book7_2_10 else
  if m=11 ∧ u=7 ∧ family=2 then book7_2_11 else
  if m=12 ∧ u=7 ∧ family=2 then book7_2_12 else
  []

end Tens

def tensorHeight (u family : ℕ) : ℕ :=
  if family=0 ∧ u=7 then 1 else family

/-- Certified Step14 floors before taking the maximum with the other reserves.
    Use depth 15 whenever this branch wins. -/
def tensorPrice (b u family parity j M : ℕ) : ℕ :=
  Tens.lookup b u (tensorHeight u family) parity j M (Tens.book u (tensorHeight u family) M)

theorem Trace.tensor_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) {b u family parity j : ℕ}
    (hb : b=H.totalDegree) (hu : u=Raw.index H)
    (hs : topSlope H=b+j)
    (hD : family=2 → Clipped.endWeight H=2)
    (hL : family=1 → Raw.index H=6 ∧ Clipped.endWeight H≤1)
    (hP : family=0 → Clipped.endWeight H≤1)
    (hE : parity=1 → b≤13 ∧ summit H%2=0)
    (hO : parity=2 → b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) :
    tensorPrice b u family parity j M ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + 15*(1007-D.natDegree) := by
  have hD' : tensorHeight u family=2 → Clipped.endWeight H=2 := by
    unfold tensorHeight
    split
    · intro h; cases h
    exact hD
  have hL' : tensorHeight u family=1 → Clipped.endWeight H≤1 := by
    unfold tensorHeight
    split
    next h => exact fun _ => hP h.1
    exact fun he => (hL he).2
  exact Tens.lookup_bound τ g hh hb hu hs hD' hL' hE hO hp M _

end Aster71.Swell
end

