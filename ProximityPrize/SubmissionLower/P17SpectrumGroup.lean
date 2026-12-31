import ProximityPrize.SubmissionLower.P16JointBridge
import ProximityPrize.SubmissionLower.P16TiltRows

section PartP16Spectrum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

/-- Store the distribution of orders once and recover all 220 costs by
multiplication by the generating polynomial of the sequence 0,1,2,... . -/
def base : ℕ := 68719476736
def block (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*base^i

theorem block_extend {n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ) :
    block m f ≡ block n f [MOD base^n] := by
  induction m, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ m hm ih =>
    have hv : f m*base^m ≡ 0 [MOD base^n] :=
      (dvd_mul_of_dvd_right (pow_dvd_pow base hm) _).modEq_zero_nat
    rw [block,sum_range_succ]
    simpa only [add_zero,block] using ih.add hv

theorem delay (n s : ℕ) : block n id * base^s ≡ block n (fun i => i-s) [MOD base^n] := by
  induction s generalizing n with
  | zero => simp; exact Nat.ModEq.refl _
  | succ s ih =>
    cases n with
    | zero => simp [block] <;> exact Nat.ModEq.refl _
    | succ n =>
      have h := ((block_extend (Nat.le_succ n) id).mul_right (base^s)).trans (ih n)
      have ht : block (n+1) (fun i => i-(s+1)) = block n (fun i => i-s) * base := by
        unfold block
        rw [sum_range_succ',sum_mul]
        simp only [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,zero_mul,add_zero,pow_succ,mul_assoc]
      rw [ht,pow_succ base s,← mul_assoc,pow_succ base n]
      exact h.mul_right' base

theorem convolution {ι : Type} (P : Finset ι) (save : ι → ℕ) (n : ℕ) :
    block n id * (∑ x ∈ P,base^save x) ≡ block n (fun i => ∑ x ∈ P,(i-save x)) [MOD base^n] := by
  induction P using Finset.induction_on with
  | empty => simp [block] <;> exact Nat.ModEq.refl _
  | @insert x s hx ih =>
    have ht : block n (fun i => ∑ t ∈ insert x s,(i-save t)) =
        block n (fun i => i-save x) + block n (fun i => ∑ t ∈ s,(i-save t)) := by
      simp only [block,sum_insert hx,add_mul,sum_add_distrib]
    rw [ht,sum_insert hx,mul_add]
    exact (delay n (save x)).add ih

theorem inside {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base) : block n f < base^n := by
  induction n with
  | zero => simp [block] <;> exact Nat.ModEq.refl _
  | succ n ih =>
    have ha := ih (fun i hi => h i (by omega))
    have hb := Nat.mul_le_mul_right (base^n) (h n (by omega))
    change (f n+1)*base^n ≤ _ at hb
    rw [add_mul,one_mul] at hb
    rw [block,sum_range_succ,pow_succ',add_comm]
    exact (Nat.add_lt_add_left ha _).trans_le hb

def read (code i : ℕ) := code % (base^(i+1)) / (base^i)
theorem read_block {n m : ℕ} {f : ℕ → ℕ} (hm : m < n) (h : ∀ i < n, f i < base) :
    read (block n f) m = f m := by
  have hh : block (m+1) f < base^(m+1) := inside (fun i hi => h i (by omega))
  have ha : block m f < base^m := inside (fun i hi => h i (by omega))
  unfold read
  rw [show block n f % base^(m+1) = block (m+1) f % base^(m+1) from block_extend hm f,
    Nat.mod_eq_of_lt hh,block,sum_range_succ,mul_comm (f m),Nat.add_mul_div_left _ _
      (show 0 < base^m by exact pow_pos (by decide : 0 < base) _)]
  rw [show (∑ i ∈ range m, f i*base^i) / base^m = 0 from Nat.div_eq_of_lt ha,zero_add]

theorem decode {ι : Type} (P : Finset ι) (save : ι → ℕ) (code : ℕ)
    (he : code = block 220 id * (∑ x ∈ P,base^save x) % base^220)
    (hc : 219 * P.card < base) (m : ℕ) (hm : m ≤ 219) :
    read code m = ∑ x ∈ P,(m-save x) := by
  let f := fun i : ℕ => ∑ x ∈ P,(i-save x)
  have h (i : ℕ) (hi : i < 220) : f i < base := by
    refine lt_of_le_of_lt ?_ hc
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => by omega
  have ha : code = block 220 f := by
    have hu : block 220 id * (∑ x ∈ P,base^save x) % base^220 =
        block 220 f % base^220 := convolution P save 220
    rw [he,hu,Nat.mod_eq_of_lt (inside h)]
  rw [ha]
  exact read_block (by omega) h

end Pine71.Contact.Spectrum
end
end PartP16Spectrum

section PartP16SpectrumLine
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

def shift (z : ℕ) := (1:ℕ) <<< (36*z)

theorem shift_eq (z : ℕ) : shift z = base^z := by
  rw [shift, Nat.shiftLeft_eq,one_mul,pow_mul]
  have h : (2:ℕ)^36 = base := by decide
  rw [h]

def geom (z d n : ℕ) := (shift (z+d*n) - shift z) / (shift d - 1)

theorem geom_eq {d : ℕ} (hd : 0 < d) (z n : ℕ) :
    geom z d n = ∑ i ∈ range n, base^(z+d*i) := by
  have hh : 1 < base^d := one_lt_pow₀ (by decide : 1 < base) hd.ne'
  have aux (k : ℕ) :
      base^(z+d*k) = (∑ i ∈ range k,base^(z+d*i))*(base^d-1) + base^z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.mul_succ, ← add_assoc, pow_add, add_mul, Nat.mul_sub_one (base^(z+d*k))]
      have hp := Nat.mul_le_mul_left (base^(z+d*k)) hh.le
      rw [mul_one] at hp
      omega
  rw [geom,shift_eq,shift_eq,shift_eq,aux n,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

def up (n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  geom 0 4 l + geom (r+3*l) 3 (h-l) +
      geom (f+r+2*h) 2 (j-h) + geom (u+j) 1 (n-j)

theorem by_ranges (n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    geom 0 4 l + geom (r+3*l) 3 (h-l) +
      geom (f+r+2*h) 2 (j-h) + geom (u+j) 1 (n-j) =
      ∑ i ∈ range n,base^(i+min (min (3*i) (2*i+r)) (min (i+f+r) u)) := by
  rw [geom_eq (by decide),geom_eq (by decide),geom_eq (by decide),geom_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    congr 1 <;> omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    congr 1 <;> omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    congr 1 <;> omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  congr 1 <;> omega

theorem up_eq (n r f u : ℕ) (hr : r ≤ f) :
    up n r f u =
      ∑ i ∈ range n,base^(i+min (min (3*i) (2*i+r)) (min (i+f+r) u)) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def back (z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  geom z 2 l + geom (z+r+l) 1 (h-l) +
      (j-h)*shift (z+f+r) + geom (z+u+1-n) 1 (n-j)

theorem reverse_ranges (z n r f u : ℕ) (hz : n ≤ z+1) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    geom z 2 l + geom (z+r+l) 1 (h-l) +
      (j-h)*shift (z+f+r) + geom (z+u+1-n) 1 (n-j) =
      ∑ i ∈ range n,base^(z-i+min (min (3*i) (2*i+r)) (min (i+f+r) u)) := by
  rw [geom_eq (by decide),geom_eq (by decide),geom_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    congr 1 <;> omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    congr 1 <;> omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [shift_eq,st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    congr 1 <;> omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  congr 1 <;> omega

theorem back_eq (z n r f u : ℕ) (hz : n ≤ z+1) (hr : r ≤ f) :
    back z n r f u =
      ∑ i ∈ range n,base^(z-i+min (min (3*i) (2*i+r)) (min (i+f+r) u)) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges z n r f u hz hr l h j hl hh hj el eh ej

end Pine71.Contact.Spectrum
end
end PartP16SpectrumLine

section PartP16SpectrumRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel.Tilt
variable {a w l p R L i g n b c d : ℕ}

def saving (w l p R L : ℕ) (x : Shape) :=
  let v := Bevel.offset L x.degree
  v + Tickets.Fourth.saved w l p R (x 0-v) (x 1) (x 2) (x 3)

theorem charge_eq (x : Shape) (m : ℕ) :
    Bevel.Tilt.charge w l p R L m x = m - saving w l p R L x := by
  simp only [Bevel.Tilt.charge,saving,Tickets.Fourth.fee,Nat.sub_sub]

def ords (z i b c s e f p : ℕ) :=
  i+Tickets.Fourth.capGain (min i (z-i)) b c s e f p

theorem saving_eq (hi : i+2*(b+c+d) ≤ L) :
    saving w l p R L (vec i b c d) = ords (L-2*(b+c+d)) i b c
        (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (R-(c+2*d)) := by
  rw [saving,deg_eq]
  let v := 2*(i+b+c+d)-L
  change v + Tickets.Fourth.saved w l p R (i-v) b c d = _
  rw [Tickets.Fourth.saved,← add_assoc,show v+(i-v)=i by unfold v; omega,
    show i-v = min i (L-2*(b+c+d)-i) by unfold v; omega]
  rfl

def line (z n b c s e f p : ℕ) :=
  let t := min (2*p) (p+min e c)
  let r := reduceR e f t
  let j := reduceF e f t
  let u := reduceU b c s e f t
  let k := min n (z/2+1)
  up k r j u + (back z (z+1-k) r j u - back z (z+1-n) r j u)

theorem line_eq (z n b c s e f p : ℕ) (hn : n ≤ z+1) :
    line z n b c s e f p = ∑ i ∈ range n, base^ords z i b c s e f p := by
  let t := min (2*p) (p+min e c)
  let r := reduceR e f t
  let j := reduceF e f t
  let u := reduceU b c s e f t
  let k := min n (z/2+1)
  have hr : r ≤ j := reduceRF ..
  have hk : k ≤ n := min_le_left ..
  change up k r j u + (back z (z+1-k) r j u - back z (z+1-n) r j u) = _
  rw [up_eq _ _ _ _ hr, back_eq _ _ _ _ _ (by omega) hr,
      back_eq _ _ _ _ _ (by omega) hr,
      show z+1-n = z+1-k-(n-k) by omega, endSum _ (show n-k ≤ z+1-k by omega)]
  conv_rhs => rw [← Nat.add_sub_of_le hk,sum_range_add]
  refine congrArg₂ Nat.add ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ords,min_eq_left (show i ≤ z-i by unfold k at *; omega),capEq]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show z+1-k-1-i = z-(k+i) by omega, show z-(z-(k+i))=k+i by omega,
      ords,min_eq_right (show z-(k+i) ≤ k+i by unfold k at *; omega),capEq]

variable {z : ℕ}
theorem box (F : Shape → ℕ) (ha : w ≤ a) (hl : 2*w ≤ L) :
    (∑ x ∈ tiles a w z p R L,F x) =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),F (vec k (g-_i-j) _i j) := by
  have e : (∑ x ∈ tiles a w z p R L,F x) =
      ∑ x ∈ indexBox a w z p R L,F (pointOf x) := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Bevel.Tilt.tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [Bevel.Tilt.tile,ord_eq,deg_eq]
      change k+(g-i-j)+i+j ≤ a ∧ (g-i-j)+2*i+3*j ≤ w ∧ j ≤ z ∧ i+j ≤ p ∧
        i+2*j ≤ R ∧ k+(g-i-j)+i+j+((g-i-j)+i+j) ≤ L
      omega
    · intro x hx
      ext i
      fin_cases i
      · rfl
      · change x 1+x 2+x 3-x 2-x 3 = x 1
        omega
      · rfl
      · rfl
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      change (⟨g-i-j+i+j,j,i,k⟩ : Indices) = _
      rw [show g-i-j+i+j = g by omega]
    intro x hx
    apply congrArg F
    ext i
    fin_cases i
    · rfl
    · change x 1 = x 1+x 2+x 3-x 2-x 3
      omega
    · rfl
    · rfl
  rw [e]
  simp only [indexBox,sum_sigma,pointOf]

def slice (a w l p R L g : ℕ) :=
  let h := min g p
  let s := min R (w-g)
  loop (fun d => loop (fun c =>
    let b := g-c-d
    line (L-2*g) (last0 a L g+1) b c (w-(b+2*c+3*d))
      (l-d) (p-(c+d)) (R-(c+2*d))) (last2 h s d+1)) (last3 l h s+1)

def sumOf (a w l p R L : ℕ) := loop (slice a w l p R L) (w+1)

theorem rowSum (ha : w ≤ a) (hl : 2*w ≤ L) :
    sumOf a w l p R L = ∑ x ∈ tiles a w l p R L, base^saving w l p R L x := by
  rw [sumOf,loop_eq,box _ ha hl]
  refine sum_congr rfl fun g hg => ?_
  rw [slice]
  simp only [loop_eq]
  refine sum_congr rfl fun d hd => sum_congr rfl fun c hc => ?_
  simp only [mem_range,last3,last2] at hg hd hc
  rw [line_eq _ _ _ _ _ _ _ _ (by unfold last0; omega)]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range,last0] at hi
  rw [saving_eq (by omega),show g-c-d+c+d = g by omega]

end Pine71.Contact.Spectrum
end
end PartP16SpectrumRows

section PartP16SpectrumBatch
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical

open Koala73.Loom Layers Raw Census Bevel.Tilt Biv MvPolynomial Module
variable {a w l p R L i g n b c d cnt dg code : ℕ}

structure Fare where
  count : ℕ
  degree : ℕ
  due : ℕ → ℕ

def Valid (a w : ℕ) (T : Fare) :=
  ∀ {k : Type} [Field k] [CharP k 2130706433] {ι : Type} [Fintype ι] {pin msg : ι → k} {r : ι → ℕ} {d n : ℕ},
    (∀ i, r i ≤ 219) → (∑ i,T.due (r i)) + d*T.degree < n*T.count →
      ∃ F ∈ physical k a w w d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(r i) ∣ tube (pin i) (msg i) F

theorem Valid.enlarge {T : Fare} (h : Valid b c T) (hb : b ≤ a) (hc : c ≤ w) :
    Valid a w T := by
  intro k _ _ ι _ pin msg r d n hr he
  obtain ⟨F,hF,h0,h⟩ := h (pin:=pin) (msg:=msg) hr he
  refine ⟨F,phys_mem.mpr ?_,h0,h⟩
  intro x hx
  obtain ⟨ht,hh⟩ := phys_mem.mp hF x hx
  obtain ⟨ha,hw,hl⟩ := entry.mp ht
  exact ⟨entry.mpr ⟨ha.trans hb,hw.trans hc,hl.trans hc⟩,hh⟩

def plain (a w : ℕ) : Fare := ⟨massFast a w,degFast a w,costFast a w⟩

theorem plain_ok (ha : w ≤ a) : Valid a w (plain a w) := by
  intro k _ _ ι _ pin msg r d n _ he
  change (∑ i,costFast a w (r i)) + d*degFast a w < n*massFast a w at he
  simp only [← cost_fast ha,←deg_fast ha,←mass_fast ha] at he
  exact split_right (r₀:=r) (Nat.lt_of_add_lt_add_right (he.trans_le (linear_lower a w d n)))

def measure (a w l p R L d n : ℕ) := loop (massAt a w l p R L d n) (w+1)

theorem measure_eq (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ n) :
    measure a w l p R L d n = Bevel.Tilt.volume a w l p R L d n := by
  rw [measure,loop_eq,mass ha hl hn]

def squash (x : ℕ) := loop (fun i => i*shift i) 220 * x % shift 220
theorem squash_eq (x : ℕ) : squash x = block 220 id * x % base^220 := by
  simp only [squash,loop_eq,shift_eq,block,id_eq]

def small (cnt dg code : ℕ) : Fare := ⟨cnt,dg,read code⟩


theorem totals (ha : w ≤ a) (hl : 2*w ≤ L)
    (hx : measure a w l p R L 0 1 = cnt)
    (hy : measure a w l p R L 1 a + dg = a*cnt) :
    (tiles a w l p R L).card = cnt ∧ (∑ x ∈ tiles a w l p R L, x.degree) = dg := by
  let S := tiles a w l p R L
  have hh : S.card = cnt := by
    rw [measure_eq ha hl (by simp)] at hx
    simpa [Bevel.Tilt.volume,S] using hx
  have hd : (∑ x ∈ S,x.degree) = dg := by
    rw [measure_eq ha hl (by simp)] at hy
    refine Nat.add_left_cancel (n:=Bevel.Tilt.volume a w l p R L 1 a) ?_
    rw [hy,←hh,mul_comm,←smul_eq_mul,←sum_const,Bevel.Tilt.volume,←sum_add_distrib]
    refine sum_congr rfl fun x h => ?_
    rw [one_mul,Nat.sub_add_cancel (Bevel.Tilt.tile.mp h).1]
  exact ⟨hh,hd⟩


theorem clipped_ok (hh : (tiles a w l p R L).card = cnt)
    (hd : (∑ x ∈ tiles a w l p R L,x.degree) = dg)
    (hcost : ∀ i ≤ 219, read code i = Bevel.Tilt.bill a w l p R L i) :
    Valid a w (small cnt dg code) := by
  intro k _ _ ι _ pin msg r d n hr hb
  let S := tiles a w l p R L
  let V := seriesSpace k S (fun x => n-d*x.degree)
  have hv : V ≤ physical k a w w d n := by
    intro F hF
    refine phys_mem.mpr fun x hx => ?_
    obtain ⟨ht,hm⟩ := series_mem.mp hF x hx
    obtain ⟨ha,hw,_⟩ := Bevel.Tilt.tile.mp ht
    have hu := hw
    rw [ord_eq] at hu
    exact ⟨entry.mpr ⟨ha,hw,by omega⟩,by omega⟩
  letI : Module.Finite k V := space_finite
  have hdim : n*cnt ≤ finrank k V + d*dg := by
    rw [←hh,←hd,mul_comm,←smul_eq_mul,←sum_const,show finrank k V = _ from
      series_dim k S (fun x => n-d*x.degree),mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => by omega
  change (∑ i,read code (r i)) + d*dg < n*cnt at hb
  rw [sum_congr rfl (fun i _ => hcost _ (hr i))] at hb
  have hi := Nat.lt_of_add_lt_add_right (hb.trans_le hdim)
  by_contra! h
  have ht := simultaneous (P:=fun i => Image (pin i) (r i)) (V:=V)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (r i))
    (by
      intro F hF hz
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := h F (hv hF) hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (hz i))))
  rw [finrank_bot,add_zero] at ht
  apply hi.not_ge
  refine ht.trans (sum_le_sum fun i _ => ?_)
  refine le_trans (Submodule.finrank_mono ?_) (Bevel.Tilt.targets_bound (n:=a) (w:=w) (l:=l) (q₀:=p) (R₀:=R) (L:=L) (pin i) (r i))
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => Bevel.Tilt.mono_tile _ _ _ (series_mem.mp hF x hx).1 _

theorem small_ok (ha : w ≤ a) (hl : 2*w ≤ L)
    (hx : measure a w l p R L 0 1 = cnt)
    (hy : measure a w l p R L 1 a + dg = a*cnt)
    (hc : 219 * cnt < base)
    (he : squash (sumOf a w l p R L) = code) :
    Valid a w (small cnt dg code) := by
  obtain ⟨hh,hd⟩ := totals ha hl hx hy
  refine clipped_ok hh hd ?_
  intro m hm
  rw [squash_eq,rowSum ha hl] at he
  rw [decode (tiles a w l p R L) (saving w l p R L) code he.symm (by rw [hh]; exact hc) _ hm]
  simp only [Bevel.Tilt.bill,charge_eq]

end Pine71.Contact.Spectrum
end
end PartP16SpectrumBatch
