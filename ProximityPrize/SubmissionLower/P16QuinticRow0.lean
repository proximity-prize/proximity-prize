import ProximityPrize.SubmissionLower.P16DoubleTangent
import ProximityPrize.SubmissionLower.P16BevelBank
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

section UnitQuinticCount
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def deg (i : ℕ) := 137-i
def wt (i : ℕ) := 61-3*i
def third (i : ℕ) := 17-i
def lastTwo (i : ℕ) := 26-i
def half (i : ℕ) := 86-i
def cap (i : ℕ) := 2*half i
def ceiling (i : ℕ) := 102*178315-i*132102
def size (i : ℕ) := Bevel.volume (deg i) (wt i) (third i) (lastTwo i) (cap i) 132102 (ceiling i)
def bill (i : ℕ) := Bevel.bill (deg i) (wt i) (third i) (lastTwo i) (cap i)
def fee (i : ℕ) := Bevel.charge (wt i) (third i) (lastTwo i) (cap i)
def total (i : ℕ) := bill i (102-5*i) +
  ∑ j ∈ range i, (bill i (102-5*j)-bill i (102-5*j-4))

def tailLen (i g : ℕ) := min (deg i-half i) (half i-g)
def clipped (i : ℕ) (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ lastTwo i then row b c d else 0

theorem count_rows (i : ℕ) (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ wt i →
      row b c d = ∑ j ∈ range (half i+1-(b+c+d)+tailLen i (b+c+d)), F (vec j b c d)) :
    rows (wt i) (third i) (clipped i row) =
      ∑ x ∈ Bevel.tiles (deg i) (wt i) (third i) (lastTwo i) (cap i),F x := by
  rw [Bevel.tiles,Hinge.pool,filter_filter,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  simp only [Bevel.slope_eq,h0,h1,h2,clipped]
  by_cases hc : c+d ≤ lastTwo i
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := half i+1-(b+c+d)+tailLen i (b+c+d)
    have hm : wt i ≤ half i := by unfold wt half;omega
    have hh : half i ≤ deg i := by unfold half deg;omega
    have ht : t ≤ deg i+1-(b+c+d) := by unfold t tailLen; omega
    have eq (j : ℕ) (hj : j < deg i+1-(b+c+d)) :
        j+b+c+d+(b+c+d) ≤ cap i ↔ j < t := by
      unfold t tailLen cap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_left ((eq j ((mem_range.mp hj).trans_le ht)).mpr (mem_range.mp hj))]
    intro j hj hn
    rw [ite_eq_right (mt (eq j (mem_range.mp hj)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (i b c d : ℕ) :=
  ramp (ceiling i-(b+c+d)*132102) 132102 (half i+1-(b+c+d)+tailLen i (b+c+d))

theorem col_rows (i : ℕ) :
    rows (wt i) (third i) (clipped i (rowArea i)) = size i := by
  refine count_rows i _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq (by decide : 0 < 132102)]
  refine sum_congr rfl fun j _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change ceiling i-((b+c+d)*132102+j*132102)=ceiling i-132102*(j+b+c+d)
  rw [show (b+c+d)*132102+j*132102=132102*(j+b+c+d) by ring]

def baseFee (i m b c d : ℕ) :=
  let s := wt i-(b+2*c+3*d)
  let f := lastTwo i-(c+d)
  let r := min (third i-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  clippedRamp m (half i+1-(b+c+d)) r f u

theorem base_eq (i m b c d : ℕ) :
    baseFee i m b c d = ∑ j ∈ range (half i+1-(b+c+d)),
      Tickets.Joint.fee (wt i) (third i) (lastTwo i) m j b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (min_le_right ..)]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved,Tickets.pairedGain,Tickets.gain]
  simp only [min_assoc,min_comm,min_left_comm]

theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (i m b c d : ℕ) :=
  let g := b+c+d
  let s := wt i-(b+2*c+3*d)
  let f := lastTwo i-(c+d)
  let r := min (third i-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  reverseRamp (m+2*g) (cap i) (half i-g) r f u -
    reverseRamp (m+2*g) (cap i) (half i-g-tailLen i g) r f u

theorem edge_eq (i m b c d : ℕ) (hw : b+2*c+3*d ≤ wt i) :
    edgeFee i m b c d =
      ∑ j ∈ range (tailLen i (b+c+d)), fee i m (vec (half i+1-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := wt i-(b+2*c+3*d)
  let f := lastTwo i-(c+d)
  let r := min (third i-d) f
  let u := min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
  change reverseRamp (m+2*g) (cap i) (half i-g) r f u -
    reverseRamp (m+2*g) (cap i) (half i-g-tailLen i g) r f u = _
  have hr : r ≤ f := min_le_right ..
  have hlen : tailLen i g ≤ half i-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen i g := mem_range.mp hj
  have hm : wt i ≤ half i := by unfold wt half;omega
  have hg : g ≤ half i := by unfold g;omega
  let t := half i-g-1-j
  let a := half i+1-g+j
  have he : a+b+c+d=half i+1+j := by unfold a g; omega
  have hi : a - Bevel.offset (cap i) (a+b+c+d) = t := by
    rw [he]; unfold a t Bevel.offset cap; omega
  have hg' : Tickets.pairedGain t b c s (third i-d) f =
      min (min (3*t) (2*t+r)) (min (t+f+r) u) := by
    dsimp only [Tickets.pairedGain,Tickets.gain,r,u]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [fee,Bevel.charge,deg_eq]
  change m+2*g+t-(cap i+min (min (3*t) (2*t+r)) (min (t+f+r) u)) =
    Tickets.Joint.fee (wt i) (third i) (lastTwo i) (m-Bevel.offset (cap i) (a+b+c+d))
      (a-Bevel.offset (cap i) (a+b+c+d)) b c d
  rw [hi,Tickets.Joint.fee,Tickets.Joint.saved,← hg']
  have hrel : 2*g+t+Bevel.offset (cap i) (a+b+c+d)+t=cap i := by
    rw [he];unfold t Bevel.offset cap;omega
  generalize Tickets.pairedGain t b c s (third i-d) f = v
  omega

def rowBill (i m b c d : ℕ) := baseFee i m b c d + edgeFee i m b c d

theorem fee_rows (i m : ℕ) :
    rows (wt i) (third i) (clipped i (rowBill i m)) = bill i m := by
  refine count_rows i (fee i m) _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq i m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [fee,Bevel.charge,deg_eq]
  change _ = Tickets.Joint.fee (wt i) (third i) (lastTwo i)
    (m-Bevel.offset (cap i) (j+b+c+d)) (j-Bevel.offset (cap i) (j+b+c+d)) b c d
  rw [show Bevel.offset (cap i) (j+b+c+d)=0 by unfold Bevel.offset cap;omega,
    Nat.sub_zero,Nat.sub_zero]

def subtotal (i : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ third i then
    loop (fun c => loop (fun b => g b c d) (wt i-3*d-2*c+1)) ((wt i-3*d)/2+1) else 0
def capacity (i : ℕ) := clipped i (rowArea i)
def demand (i m : ℕ) := clipped i (rowBill i m)

theorem table (i : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ)
    (h : ∀ d : ℕ,d<wt i/3+1 → subtotal i g d = data d) :
    rows (wt i) (third i) g = loop data (wt i/3+1) := by
  unfold rows
  rw [loop_eq,loop_eq]
  exact sum_congr rfl fun d hd => h d (mem_range.mp hd)

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticCount

section UnitQuinticJet
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev Output (α : k) := Form k → Image α 102
def level (j : ℕ) := 102-5*j
def liftJet (α : k) (i j : ℕ) : Form k →ₗ[k] Output α :=
  LinearMap.pi fun y => (project α 102).comp (LinearMap.mulLeft k
    ((lineX α ^5*y)^j * (xx 3+lineX α*y)^(i-j)))

theorem liftJet_val (α : k) (i j : ℕ) (F y : Form k) :
    liftJet α i j F y =
    project α 102 (((lineX α ^5*y)^j * (xx 3+lineX α*y)^(i-j))*F) := rfl

def descend (α : k) (i j : ℕ) : Image α (level j) →ₗ[k] Output α :=
  ((closed α (level j)).restrictScalars k).liftQ (liftJet α i j) (by
    intro G hG
    have h : lineX α ^ level j ∣ G := Ideal.mem_span_singleton.mp hG
    rw [LinearMap.mem_ker]
    funext y
    rw [liftJet_val,Pi.zero_apply,project_zero,mul_pow,←pow_mul]
    have hm := mul_dvd_mul (dvd_refl (lineX α ^ (5*j))) h
    rw [←pow_add] at hm
    rw [show lineX α ^ (5*j) * y^j * (xx 3+lineX α*y)^(i-j)*G =
        lineX α ^ (5*j)*G*(y^j*(xx 3+lineX α*y)^(i-j)) by ring]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by unfold level;omega : 102 ≤ 5*j+level j)).trans hm) _)

theorem descend_val (α : k) (i j : ℕ) (G : Form k) :
    descend α i j (project α (level j) G) = liftJet α i j G := rfl

def keys (i j : ℕ) :=
  (Bevel.tiles (deg i) (wt i) (third i) (lastTwo i) (cap i)).sigma
    fun x => range (if j=i then fee i (level j) x else min 4 (fee i (level j) x))

theorem keys_end (i : ℕ) : (keys i i).card = bill i (level i) := by
  simp only [keys,card_sigma,card_range,ite_true,bill,Bevel.bill,fee]

theorem keys_first (i j : ℕ) (hj : j < i) :
    (keys i j).card = bill i (level j)-bill i (level j-4) := by
  apply Nat.eq_sub_of_add_eq
  simp only [keys,card_sigma,card_range,if_neg (ne_of_lt hj),bill,Bevel.bill,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [fee,Bevel.charge,Tickets.Joint.fee]
  omega

def schedule := (range 6).sigma fun i => (range (i+1)).sigma (keys i)
theorem card_eq : schedule.card = ∑ i ∈ range 6,total i := by
  simp only [schedule,card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ,keys_end,add_comm]
  exact congrArg₂ Nat.add rfl (sum_congr rfl (fun j hj => keys_first _ _ (mem_range.mp hj)))

def column (α : k) (s : ↥schedule) : Output α :=
  let v := s.val
  let x := v.2.2.1
  liftJet α v.1 v.2.1 ((unitJet α).raw v.2.2.2 (x 0) (x 1) (x 2) (x 3))

def pool (α : k) : Submodule k (Output α) := Submodule.span k (Set.range (column α))

instance finite_pool : Module.Finite k (pool α) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem pool_bound (α : k) : finrank k (pool α) ≤ ∑ i ∈ range 6,total i := by
  rw [pool,←card_eq,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

abbrev space (α : k) (i j : ℕ) :=
  Bevel.targets α (deg i) (wt i) (third i) (lastTwo i) (cap i) (level j)

theorem spill (α : k) (h : ℕ) (hi : 0 < i) (hi' : i<6)
    (ha : a+b+c+d ≤ deg i) (hw : b+2*c+3*d ≤ wt i)
    (hd : d ≤ third i) (hc : c+d ≤ lastTwo i) (htop : a+b+c+d+(b+c+d) ≤ cap i) :
    project α (level j) (xx 3 * (unitJet α).raw (h+4) a b c d) ∈ space α (i-1) j := by
  have raw (h a b c d : ℕ) (ha : a+b+c+d ≤ deg (i-1)) (hw : b+2*c+3*d ≤ wt (i-1))
      (hd : d ≤ third (i-1)) (hc : c+d ≤ lastTwo (i-1))
      (htop : a+b+c+d+(b+c+d) ≤ cap (i-1)) :
      project α (level j) ((unitJet α).raw h a b c d) ∈ space α (i-1) j :=
    Bevel.raw_tile α h (level j) ha hw hd hc htop
  unfold deg wt third lastTwo cap half at *
  have M := raw h (a+1) b c d (by omega) (by omega) (by omega) (by omega) (by omega)
  have N := raw (h+1) a (b+1) c d (by omega) (by omega) (by omega) (by omega) (by omega)
  have P := raw (h+2) a b (c+1) d (by omega) (by omega) (by omega) (by omega) (by omega)
  have S := raw (h+3) a b c (d+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have L := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
  rw [← map_sub,← map_add,← map_sub] at L
  convert L using 2
  simp only [Jet.raw,unitJet,pow_add,pow_one]
  unfold lead
  ring

theorem late (α : k) (h : ℕ) (hj : j < i) :
    liftJet α i j ((unitJet α).raw (h+4) a b c d) =
      liftJet α (i-1) j (xx 3 * (unitJet α).raw (h+4) a b c d) +
      liftJet α i (j+1) ((unitJet α).raw h a b c d) := by
  funext y
  rw [Pi.add_apply,liftJet_val,liftJet_val,liftJet_val,←map_add]
  congr 1
  rw [show i-j=(i-1-j)+1 by omega,show i-(j+1)=i-1-j by omega]
  simp only [unitJet,Jet.raw,pow_add,pow_one]
  ring

theorem cover (α : k) (i j : ℕ) (hi : i<6) (hj : j ≤ i) :
    space α i j ≤ (pool α).comap (descend α i j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
  rw [Bevel.keys,mem_sigma,mem_range] at hx
  change descend α i j (col α (level j) x h) ∈ pool α
  rw [col,descend_val]
  by_cases hh : j=i ∨ h<4
  · have H : (⟨i,⟨j,⟨x,h⟩⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : Shape, ℕ) ∈ schedule := by
      refine mem_sigma.mpr ⟨mem_range.mpr hi,mem_sigma.mpr ⟨mem_range.mpr (show j < i+1 by omega),?_⟩⟩
      refine mem_sigma.mpr ⟨hx.1,mem_range.mpr ?_⟩
      dsimp only
      split
      · exact hx.2
      · exact lt_min (by omega) hx.2
    exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩)
  obtain ⟨hl,hw,hd,hc,ht⟩ := Bevel.tile.mp hx.1
  rw [deg_eq] at hl ht
  rw [ord_eq] at hw
  rw [←Nat.sub_add_cancel (by omega : 4 ≤ h),late α (h-4) (by omega : j < i)]
  refine Submodule.add_mem _ ?_ ?_
  · rw [←descend_val]
    exact cover α (i-1) j (by omega) (by omega)
      (spill α (h-4) (by omega : 0 < i) hi hl hw hd hc ht)
  · rw [←descend_val]
    exact cover α i (j+1) hi (by omega) (Bevel.raw_tile α (h-4) _ hl hw hd hc ht)
termination_by (i,i-j)
decreasing_by all_goals simp_wf <;> omega

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticJet
end

section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
section

namespace Pine71.Contact.JointSeed.Quintic.Fast
open Koala73.Geometry Koala73.Geometry.HalyardP16
private def leastN (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b

private theorem leastN_eq (x y : ℕ) : leastN x y = min x y := by
  by_cases h : x≤y
  · rw [leastN,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble x y=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [leastN,hh,min_eq_right (by omega)]


private def mostN (a b : ℕ) := match Nat.ble a b with
  | true => b
  | false => a
private theorem mostN_eq (x y : ℕ) : mostN x y = max x y := by
  by_cases h : x≤y
  · rw [mostN,Nat.ble_eq.mpr h,max_eq_right h]
  · have hh : Nat.ble x y=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [mostN,hh,max_eq_left (by omega)]

private def lineN (m s n : ℕ) :=
  let j := leastN n (Nat.add (Nat.div m s) 1)
  Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2
private theorem lineN_eq (m s n : ℕ) : lineN m s n = ramp m s n := by
  simp only [lineN,leastN_eq,ramp]
  <;> rfl
private def firstN (m n r f u : ℕ) :=
  let l := leastN n (Nat.add (leastN r (Nat.div u 3)) 1)
  let h := leastN n (mostN l (Nat.add (leastN f (Nat.div (Nat.sub u r) 2)) 1))
  let j := leastN n (mostN h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (lineN m 4 l)
    (lineN (Nat.sub (Nat.sub m r) (Nat.mul 3 l)) 3 (Nat.sub h l)))
    (lineN (Nat.sub (Nat.sub m (Nat.add f r)) (Nat.mul 2 h)) 2 (Nat.sub j h)))
    (lineN (Nat.sub (Nat.sub m u) j) 1 (Nat.sub n j))
private theorem firstN_eq (m n r f u : ℕ) : firstN m n r f u = clippedRamp m n r f u := by
  simp only [firstN,lineN_eq,leastN_eq,mostN_eq,clippedRamp]
  <;> rfl

private def revN (m z n r f u : ℕ) :=
  let l := leastN n (Nat.add (leastN r (Nat.div u 3)) 1)
  let h := leastN n (mostN l (Nat.add (leastN f (Nat.div (Nat.sub u r) 2)) 1))
  let j := leastN n (mostN h (Nat.add (Nat.sub u (Nat.add f r)) 1))
  Nat.add (Nat.add (Nat.add (lineN (Nat.sub m z) 2 l)
    (lineN (Nat.sub (Nat.sub (Nat.sub m z) r) l) 1 (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub (Nat.sub m z) (Nat.add f r))))
    (lineN (Nat.sub (Nat.sub (Nat.sub (Nat.add m n) 1) z) u) 1 (Nat.sub n j))
private theorem revN_eq (m z n r f u : ℕ) : revN m z n r f u = reverseRamp m z n r f u := by
  simp only [revN,lineN_eq,leastN_eq,mostN_eq,reverseRamp]
  <;> rfl
private theorem rev_zero (m z n r f u : ℕ) (hm : m≤z) (hn : m+n≤z+u+1) :
    reverseRamp m z n r f u = 0 := by
  have h (s n : ℕ) : ramp 0 s n = 0 := by simp [ramp]
  simp [reverseRamp, Nat.sub_eq_zero_of_le hm, show m+n-1-z-u=0 by omega,h]

private def backN (m z n r f u : ℕ) :=
  match Nat.ble m z && Nat.ble (Nat.add m n) (Nat.add (Nat.add z u) 1) with
  | true => 0
  | false => revN m z n r f u

private theorem backN_eq (m z n r f u : ℕ) : backN m z n r f u = reverseRamp m z n r f u := by
  unfold backN
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact (rev_zero m z n r f u h.1 h.2).symm
  exact revN_eq ..

private def limN (b c s e : ℕ) :=
  leastN (leastN (leastN (Nat.mul 3 s) (Nat.add (Nat.mul 2 s) e))
    (leastN (Nat.add (Nat.add s b) c) (Nat.add (Nat.add s b) e)))
    (leastN (Nat.div (Nat.add (Nat.mul 6 s) (Nat.mul 3 b)) 4)
      (Nat.div (Nat.add (Nat.add (Nat.mul 4 s) (Nat.mul 2 b)) e) 3))
private theorem limN_eq (b c s e : ℕ) : limN b c s e = Tickets.limit b c s e := by
  simp only [limN,leastN_eq,Tickets.limit]
  <;> rfl

private def billN (i m b c d : ℕ) :=
  let g := Nat.add (Nat.add b c) d
  let s := Nat.sub (wt i) (Nat.add (Nat.add b (Nat.mul 2 c)) (Nat.mul 3 d))
  let f := Nat.sub (lastTwo i) (Nat.add c d)
  let r := leastN (Nat.sub (third i) d) f
  let u := leastN (limN b c s r)
    (leastN (Nat.add (Nat.add s f) r) (Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul 2 s) b) f) r) 2))
  let k := Nat.add m (Nat.mul 2 g)
  let n := Nat.sub (half i) g
  let l := leastN (Nat.sub (deg i) (half i)) n
  Nat.add (firstN m (Nat.sub (Nat.add (half i) 1) g) r f u)
    (Nat.sub (backN k (cap i) n r f u) (backN k (cap i) (Nat.sub n l) r f u))

private theorem billN_eq (i m b c d : ℕ) : billN i m b c d = rowBill i m b c d := by
  simp only [billN,firstN_eq,backN_eq,leastN_eq,limN_eq,rowBill,edgeFee,baseFee,tailLen]
  <;> rfl

def costN (i m d : ℕ) := subtotal i (clipped i (billN i m)) d
theorem cost_eq (i m d : ℕ) : costN i m d = subtotal i (demand i m) d := by
  rw [costN,show billN i m = rowBill i m by funext b c d;exact billN_eq ..];rfl
end Pine71.Contact.JointSeed.Quintic.Fast
end
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

section UnitQuinticRow0
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data0_0r0 : subtotal 0 (capacity 0) 0 = 752271323382 := by decide +kernel
private theorem data0_0r1 : subtotal 0 (capacity 0) 1 = 690046633146 := by decide +kernel
private theorem data0_0r2 : subtotal 0 (capacity 0) 2 = 629813630004 := by decide +kernel
private theorem data0_0r3 : subtotal 0 (capacity 0) 3 = 571649534790 ∧ subtotal 0 (capacity 0) 4 = 515631568338 ∧ subtotal 0 (capacity 0) 5 = 461836951482 := by decide +kernel
private theorem data0_0r6 : subtotal 0 (capacity 0) 6 = 410342905056 ∧ subtotal 0 (capacity 0) 7 = 361226649894 ∧ subtotal 0 (capacity 0) 8 = 314565406830 ∧ subtotal 0 (capacity 0) 9 = 270436396698 := by decide +kernel
private theorem data0_0r10 : subtotal 0 (capacity 0) 10 = 228916840332 ∧ subtotal 0 (capacity 0) 11 = 190930087650 ∧ subtotal 0 (capacity 0) 12 = 155722248084 ∧ subtotal 0 (capacity 0) 13 = 124231821336 ∧ subtotal 0 (capacity 0) 14 = 95690163360 := by decide +kernel
private theorem data0_0r15 : subtotal 0 (capacity 0) 15 = 71051355630 ∧ subtotal 0 (capacity 0) 16 = 49533789312 ∧ subtotal 0 (capacity 0) 17 = 32110694406 ∧ subtotal 0 (capacity 0) 18 = 0 ∧ subtotal 0 (capacity 0) 19 = 0 ∧ subtotal 0 (capacity 0) 20 = 0 := by decide +kernel
private def data0_0 (d : ℕ) := ([752271323382,690046633146,629813630004,571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test0_0 (d : ℕ) (hd : d<wt 0/3+1) : subtotal 0 (capacity 0) d = data0_0 d := by
  change d < 21 at hd
  interval_cases d
  · exact data0_0r0
  · exact data0_0r1
  · exact data0_0r2
  · exact data0_0r3.1
  · exact data0_0r3.2.1
  · exact data0_0r3.2.2
  · exact data0_0r6.1
  · exact data0_0r6.2.1
  · exact data0_0r6.2.2.1
  · exact data0_0r6.2.2.2
  · exact data0_0r10.1
  · exact data0_0r10.2.1
  · exact data0_0r10.2.2.1
  · exact data0_0r10.2.2.2.1
  · exact data0_0r10.2.2.2.2
  · exact data0_0r15.1
  · exact data0_0r15.2.1
  · exact data0_0r15.2.2.1
  · exact data0_0r15.2.2.2.1
  · exact data0_0r15.2.2.2.2.1
  · exact data0_0r15.2.2.2.2.2
private theorem calc0_0 : size 0 = 5926007999730 := by
  rw [← col_rows 0]
  refine Eq.trans (table 0 (capacity 0) data0_0 test0_0) ?_
  decide +kernel
private theorem data0_1r0 : subtotal 0 (demand 0 102) 0 = 2534631 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r1 : subtotal 0 (demand 0 102) 1 = 2376964 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r2 : subtotal 0 (demand 0 102) 2 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r3 : subtotal 0 (demand 0 102) 3 = 2064225 ∧ subtotal 0 (demand 0 102) 4 = 1908745 ∧ subtotal 0 (demand 0 102) 5 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r6 : subtotal 0 (demand 0 102) 6 = 1599444 ∧ subtotal 0 (demand 0 102) 7 = 1445935 ∧ subtotal 0 (demand 0 102) 8 = 1293595 ∧ subtotal 0 (demand 0 102) 9 = 1142880 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r10 : subtotal 0 (demand 0 102) 10 = 994366 ∧ subtotal 0 (demand 0 102) 11 = 852874 ∧ subtotal 0 (demand 0 102) 12 = 715428 ∧ subtotal 0 (demand 0 102) 13 = 587336 ∧ subtotal 0 (demand 0 102) 14 = 465665 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data0_1r15 : subtotal 0 (demand 0 102) 15 = 356229 ∧ subtotal 0 (demand 0 102) 16 = 256132 ∧ subtotal 0 (demand 0 102) 17 = 171738 ∧ subtotal 0 (demand 0 102) 18 = 0 ∧ subtotal 0 (demand 0 102) 19 = 0 ∧ subtotal 0 (demand 0 102) 20 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data0_1 (d : ℕ) := ([2534631,2376964,2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test0_1 (d : ℕ) (hd : d<wt 0/3+1) : subtotal 0 (demand 0 102) d = data0_1 d := by
  change d < 21 at hd
  interval_cases d
  · exact data0_1r0
  · exact data0_1r1
  · exact data0_1r2
  · exact data0_1r3.1
  · exact data0_1r3.2.1
  · exact data0_1r3.2.2
  · exact data0_1r6.1
  · exact data0_1r6.2.1
  · exact data0_1r6.2.2.1
  · exact data0_1r6.2.2.2
  · exact data0_1r10.1
  · exact data0_1r10.2.1
  · exact data0_1r10.2.2.1
  · exact data0_1r10.2.2.2.1
  · exact data0_1r10.2.2.2.2
  · exact data0_1r15.1
  · exact data0_1r15.2.1
  · exact data0_1r15.2.2.1
  · exact data0_1r15.2.2.2.1
  · exact data0_1r15.2.2.2.2.1
  · exact data0_1r15.2.2.2.2.2
private theorem calc0_1 : bill 0 102 = 22740223 := by
  rw [← fee_rows 0 102]
  refine Eq.trans (table 0 (demand 0 102) data0_1 test0_1) ?_
  decide +kernel
theorem layer0 : size 0 = 5926007999730 ∧ total 0 = 22740223 := by
  refine ⟨calc0_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc0_1]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticRow0

section UnitQuinticRow1
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data1_0r0 : subtotal 1 (capacity 1) 0 = 690046633146 := by decide +kernel
private theorem data1_0r1 : subtotal 1 (capacity 1) 1 = 629813630004 := by decide +kernel
private theorem data1_0r2 : subtotal 1 (capacity 1) 2 = 571649534790 := by decide +kernel
private theorem data1_0r3 : subtotal 1 (capacity 1) 3 = 515631568338 ∧ subtotal 1 (capacity 1) 4 = 461836951482 ∧ subtotal 1 (capacity 1) 5 = 410342905056 := by decide +kernel
private theorem data1_0r6 : subtotal 1 (capacity 1) 6 = 361226649894 ∧ subtotal 1 (capacity 1) 7 = 314565406830 ∧ subtotal 1 (capacity 1) 8 = 270436396698 ∧ subtotal 1 (capacity 1) 9 = 228916840332 := by decide +kernel
private theorem data1_0r10 : subtotal 1 (capacity 1) 10 = 190930087650 ∧ subtotal 1 (capacity 1) 11 = 155722248084 ∧ subtotal 1 (capacity 1) 12 = 124231821336 ∧ subtotal 1 (capacity 1) 13 = 95690163360 ∧ subtotal 1 (capacity 1) 14 = 71051355630 := by decide +kernel
private theorem data1_0r15 : subtotal 1 (capacity 1) 15 = 49533789312 ∧ subtotal 1 (capacity 1) 16 = 32110694406 ∧ subtotal 1 (capacity 1) 17 = 0 ∧ subtotal 1 (capacity 1) 18 = 0 ∧ subtotal 1 (capacity 1) 19 = 0 := by decide +kernel
private def data1_0 (d : ℕ) := ([690046633146,629813630004,571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_0 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (capacity 1) d = data1_0 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_0r0
  · exact data1_0r1
  · exact data1_0r2
  · exact data1_0r3.1
  · exact data1_0r3.2.1
  · exact data1_0r3.2.2
  · exact data1_0r6.1
  · exact data1_0r6.2.1
  · exact data1_0r6.2.2.1
  · exact data1_0r6.2.2.2
  · exact data1_0r10.1
  · exact data1_0r10.2.1
  · exact data1_0r10.2.2.1
  · exact data1_0r10.2.2.2.1
  · exact data1_0r10.2.2.2.2
  · exact data1_0r15.1
  · exact data1_0r15.2.1
  · exact data1_0r15.2.2.1
  · exact data1_0r15.2.2.2.1
  · exact data1_0r15.2.2.2.2
private theorem calc1_0 : size 1 = 5173736676348 := by
  rw [← col_rows 1]
  refine Eq.trans (table 1 (capacity 1) data1_0 test1_0) ?_
  decide +kernel
private theorem data1_1r0 : subtotal 1 (demand 1 97) 0 = 2096572 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r1 : subtotal 1 (demand 1 97) 1 = 1958320 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r2 : subtotal 1 (demand 1 97) 2 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r3 : subtotal 1 (demand 1 97) 3 = 1684818 ∧ subtotal 1 (demand 1 97) 4 = 1549140 ∧ subtotal 1 (demand 1 97) 5 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r6 : subtotal 1 (demand 1 97) 6 = 1279760 ∧ subtotal 1 (demand 1 97) 7 = 1146350 ∧ subtotal 1 (demand 1 97) 8 = 1014188 ∧ subtotal 1 (demand 1 97) 9 = 883720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r10 : subtotal 1 (demand 1 97) 10 = 759202 ∧ subtotal 1 (demand 1 97) 11 = 637943 ∧ subtotal 1 (demand 1 97) 12 = 524671 ∧ subtotal 1 (demand 1 97) 13 = 416755 ∧ subtotal 1 (demand 1 97) 14 = 319429 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_1r15 : subtotal 1 (demand 1 97) 15 = 230132 ∧ subtotal 1 (demand 1 97) 16 = 154638 ∧ subtotal 1 (demand 1 97) 17 = 0 ∧ subtotal 1 (demand 1 97) 18 = 0 ∧ subtotal 1 (demand 1 97) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_1 (d : ℕ) := ([2096572,1958320,1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_1 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 97) d = data1_1 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_1r0
  · exact data1_1r1
  · exact data1_1r2
  · exact data1_1r3.1
  · exact data1_1r3.2.1
  · exact data1_1r3.2.2
  · exact data1_1r6.1
  · exact data1_1r6.2.1
  · exact data1_1r6.2.2.1
  · exact data1_1r6.2.2.2
  · exact data1_1r10.1
  · exact data1_1r10.2.1
  · exact data1_1r10.2.2.1
  · exact data1_1r10.2.2.2.1
  · exact data1_1r10.2.2.2.2
  · exact data1_1r15.1
  · exact data1_1r15.2.1
  · exact data1_1r15.2.2.1
  · exact data1_1r15.2.2.2.1
  · exact data1_1r15.2.2.2.2
private theorem calc1_1 : bill 1 97 = 17890890 := by
  rw [← fee_rows 1 97]
  refine Eq.trans (table 1 (demand 1 97) data1_1 test1_1) ?_
  decide +kernel
private theorem data1_2r0 : subtotal 1 (demand 1 102) 0 = 2376964 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r1 : subtotal 1 (demand 1 102) 1 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r2 : subtotal 1 (demand 1 102) 2 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r3 : subtotal 1 (demand 1 102) 3 = 1908745 ∧ subtotal 1 (demand 1 102) 4 = 1753786 ∧ subtotal 1 (demand 1 102) 5 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r6 : subtotal 1 (demand 1 102) 6 = 1445935 ∧ subtotal 1 (demand 1 102) 7 = 1293595 ∧ subtotal 1 (demand 1 102) 8 = 1142880 ∧ subtotal 1 (demand 1 102) 9 = 994366 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r10 : subtotal 1 (demand 1 102) 10 = 852874 ∧ subtotal 1 (demand 1 102) 11 = 715428 ∧ subtotal 1 (demand 1 102) 12 = 587336 ∧ subtotal 1 (demand 1 102) 13 = 465665 ∧ subtotal 1 (demand 1 102) 14 = 356229 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_2r15 : subtotal 1 (demand 1 102) 15 = 256132 ∧ subtotal 1 (demand 1 102) 16 = 171738 ∧ subtotal 1 (demand 1 102) 17 = 0 ∧ subtotal 1 (demand 1 102) 18 = 0 ∧ subtotal 1 (demand 1 102) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_2 (d : ℕ) := ([2376964,2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_2 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 102) d = data1_2 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_2r0
  · exact data1_2r1
  · exact data1_2r2
  · exact data1_2r3.1
  · exact data1_2r3.2.1
  · exact data1_2r3.2.2
  · exact data1_2r6.1
  · exact data1_2r6.2.1
  · exact data1_2r6.2.2.1
  · exact data1_2r6.2.2.2
  · exact data1_2r10.1
  · exact data1_2r10.2.1
  · exact data1_2r10.2.2.1
  · exact data1_2r10.2.2.2.1
  · exact data1_2r10.2.2.2.2
  · exact data1_2r15.1
  · exact data1_2r15.2.1
  · exact data1_2r15.2.2.1
  · exact data1_2r15.2.2.2.1
  · exact data1_2r15.2.2.2.2
private theorem calc1_2 : bill 1 102 = 20205592 := by
  rw [← fee_rows 1 102]
  refine Eq.trans (table 1 (demand 1 102) data1_2 test1_2) ?_
  decide +kernel
private theorem data1_3r0 : subtotal 1 (demand 1 98) 0 = 2151000 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r1 : subtotal 1 (demand 1 98) 1 = 2009205 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r2 : subtotal 1 (demand 1 98) 2 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r3 : subtotal 1 (demand 1 98) 3 = 1728382 ∧ subtotal 1 (demand 1 98) 4 = 1588978 ∧ subtotal 1 (demand 1 98) 5 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r6 : subtotal 1 (demand 1 98) 6 = 1312145 ∧ subtotal 1 (demand 1 98) 7 = 1175060 ∧ subtotal 1 (demand 1 98) 8 = 1039292 ∧ subtotal 1 (demand 1 98) 9 = 905313 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r10 : subtotal 1 (demand 1 98) 10 = 777490 ∧ subtotal 1 (demand 1 98) 11 = 653077 ∧ subtotal 1 (demand 1 98) 12 = 536916 ∧ subtotal 1 (demand 1 98) 13 = 426317 ∧ subtotal 1 (demand 1 98) 14 = 326627 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data1_3r15 : subtotal 1 (demand 1 98) 15 = 235220 ∧ subtotal 1 (demand 1 98) 16 = 157986 ∧ subtotal 1 (demand 1 98) 17 = 0 ∧ subtotal 1 (demand 1 98) 18 = 0 ∧ subtotal 1 (demand 1 98) 19 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data1_3 (d : ℕ) := ([2151000,2009205,1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test1_3 (d : ℕ) (hd : d<wt 1/3+1) : subtotal 1 (demand 1 98) d = data1_3 d := by
  change d < 20 at hd
  interval_cases d
  · exact data1_3r0
  · exact data1_3r1
  · exact data1_3r2
  · exact data1_3r3.1
  · exact data1_3r3.2.1
  · exact data1_3r3.2.2
  · exact data1_3r6.1
  · exact data1_3r6.2.1
  · exact data1_3r6.2.2.1
  · exact data1_3r6.2.2.2
  · exact data1_3r10.1
  · exact data1_3r10.2.1
  · exact data1_3r10.2.2.1
  · exact data1_3r10.2.2.2.1
  · exact data1_3r10.2.2.2.2
  · exact data1_3r15.1
  · exact data1_3r15.2.1
  · exact data1_3r15.2.2.1
  · exact data1_3r15.2.2.2.1
  · exact data1_3r15.2.2.2.2
private theorem calc1_3 : bill 1 98 = 18341618 := by
  rw [← fee_rows 1 98]
  refine Eq.trans (table 1 (demand 1 98) data1_3 test1_3) ?_
  decide +kernel
theorem layer1 : size 1 = 5173736676348 ∧ total 1 = 19754864 := by
  refine ⟨calc1_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc1_1,calc1_2,calc1_3]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticRow1
end

section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data2_0r0 : subtotal 2 (capacity 2) 0 = 629813630004 := by decide +kernel
private theorem data2_0r1 : subtotal 2 (capacity 2) 1 = 571649534790 := by decide +kernel
private theorem data2_0r2 : subtotal 2 (capacity 2) 2 = 515631568338 := by decide +kernel
private theorem data2_0r3 : subtotal 2 (capacity 2) 3 = 461836951482 ∧ subtotal 2 (capacity 2) 4 = 410342905056 ∧ subtotal 2 (capacity 2) 5 = 361226649894 := by decide +kernel
private theorem data2_0r6 : subtotal 2 (capacity 2) 6 = 314565406830 ∧ subtotal 2 (capacity 2) 7 = 270436396698 ∧ subtotal 2 (capacity 2) 8 = 228916840332 ∧ subtotal 2 (capacity 2) 9 = 190930087650 := by decide +kernel
private theorem data2_0r10 : subtotal 2 (capacity 2) 10 = 155722248084 ∧ subtotal 2 (capacity 2) 11 = 124231821336 ∧ subtotal 2 (capacity 2) 12 = 95690163360 ∧ subtotal 2 (capacity 2) 13 = 71051355630 ∧ subtotal 2 (capacity 2) 14 = 49533789312 := by decide +kernel
private theorem data2_0r15 : subtotal 2 (capacity 2) 15 = 32110694406 ∧ subtotal 2 (capacity 2) 16 = 0 ∧ subtotal 2 (capacity 2) 17 = 0 ∧ subtotal 2 (capacity 2) 18 = 0 := by decide +kernel
private def data2_0 (d : ℕ) := ([629813630004,571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_0 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (capacity 2) d = data2_0 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_0r0
  · exact data2_0r1
  · exact data2_0r2
  · exact data2_0r3.1
  · exact data2_0r3.2.1
  · exact data2_0r3.2.2
  · exact data2_0r6.1
  · exact data2_0r6.2.1
  · exact data2_0r6.2.2.1
  · exact data2_0r6.2.2.2
  · exact data2_0r10.1
  · exact data2_0r10.2.1
  · exact data2_0r10.2.2.1
  · exact data2_0r10.2.2.2.1
  · exact data2_0r10.2.2.2.2
  · exact data2_0r15.1
  · exact data2_0r15.2.1
  · exact data2_0r15.2.2.1
  · exact data2_0r15.2.2.2
private theorem calc2_0 : size 2 = 4483690043202 := by
  rw [← col_rows 2]
  refine Eq.trans (table 2 (capacity 2) data2_0 test2_0) ?_
  decide +kernel
private theorem data2_1r0 : subtotal 2 (demand 2 92) 0 = 1714955 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r1 : subtotal 2 (demand 2 92) 1 = 1594920 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r2 : subtotal 2 (demand 2 92) 2 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r3 : subtotal 2 (demand 2 92) 3 = 1358061 ∧ subtotal 2 (demand 2 92) 4 = 1240789 ∧ subtotal 2 (demand 2 92) 5 = 1124190 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r6 : subtotal 2 (demand 2 92) 6 = 1008340 ∧ subtotal 2 (demand 2 92) 7 = 893435 ∧ subtotal 2 (demand 2 92) 8 = 779791 ∧ subtotal 2 (demand 2 92) 9 = 671124 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r10 : subtotal 2 (demand 2 92) 10 = 565003 ∧ subtotal 2 (demand 2 92) 11 = 465606 ∧ subtotal 2 (demand 2 92) 12 = 370595 ∧ subtotal 2 (demand 2 92) 13 = 284654 ∧ subtotal 2 (demand 2 92) 14 = 205532 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_1r15 : subtotal 2 (demand 2 92) 15 = 138438 ∧ subtotal 2 (demand 2 92) 16 = 0 ∧ subtotal 2 (demand 2 92) 17 = 0 ∧ subtotal 2 (demand 2 92) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_1 (d : ℕ) := ([1714955,1594920,1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_1 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 92) d = data2_1 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_1r0
  · exact data2_1r1
  · exact data2_1r2
  · exact data2_1r3.1
  · exact data2_1r3.2.1
  · exact data2_1r3.2.2
  · exact data2_1r6.1
  · exact data2_1r6.2.1
  · exact data2_1r6.2.2.1
  · exact data2_1r6.2.2.2
  · exact data2_1r10.1
  · exact data2_1r10.2.1
  · exact data2_1r10.2.2.1
  · exact data2_1r10.2.2.2.1
  · exact data2_1r10.2.2.2.2
  · exact data2_1r15.1
  · exact data2_1r15.2.1
  · exact data2_1r15.2.2.1
  · exact data2_1r15.2.2.2
private theorem calc2_1 : bill 2 92 = 13891483 := by
  rw [← fee_rows 2 92]
  refine Eq.trans (table 2 (demand 2 92) data2_1 test2_1) ?_
  decide +kernel
private theorem data2_2r0 : subtotal 2 (demand 2 102) 0 = 2220250 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r1 : subtotal 2 (demand 2 102) 1 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r2 : subtotal 2 (demand 2 102) 2 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r3 : subtotal 2 (demand 2 102) 3 = 1753786 ∧ subtotal 2 (demand 2 102) 4 = 1599444 ∧ subtotal 2 (demand 2 102) 5 = 1445935 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r6 : subtotal 2 (demand 2 102) 6 = 1293595 ∧ subtotal 2 (demand 2 102) 7 = 1142880 ∧ subtotal 2 (demand 2 102) 8 = 994366 ∧ subtotal 2 (demand 2 102) 9 = 852874 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r10 : subtotal 2 (demand 2 102) 10 = 715428 ∧ subtotal 2 (demand 2 102) 11 = 587336 ∧ subtotal 2 (demand 2 102) 12 = 465665 ∧ subtotal 2 (demand 2 102) 13 = 356229 ∧ subtotal 2 (demand 2 102) 14 = 256132 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_2r15 : subtotal 2 (demand 2 102) 15 = 171738 ∧ subtotal 2 (demand 2 102) 16 = 0 ∧ subtotal 2 (demand 2 102) 17 = 0 ∧ subtotal 2 (demand 2 102) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_2 (d : ℕ) := ([2220250,2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_2 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 102) d = data2_2 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_2r0
  · exact data2_2r1
  · exact data2_2r2
  · exact data2_2r3.1
  · exact data2_2r3.2.1
  · exact data2_2r3.2.2
  · exact data2_2r6.1
  · exact data2_2r6.2.1
  · exact data2_2r6.2.2.1
  · exact data2_2r6.2.2.2
  · exact data2_2r10.1
  · exact data2_2r10.2.1
  · exact data2_2r10.2.2.1
  · exact data2_2r10.2.2.2.1
  · exact data2_2r10.2.2.2.2
  · exact data2_2r15.1
  · exact data2_2r15.2.1
  · exact data2_2r15.2.2.1
  · exact data2_2r15.2.2.2
private theorem calc2_2 : bill 2 102 = 17828628 := by
  rw [← fee_rows 2 102]
  refine Eq.trans (table 2 (demand 2 102) data2_2 test2_2) ?_
  decide +kernel
private theorem data2_3r0 : subtotal 2 (demand 2 98) 0 = 2009205 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r1 : subtotal 2 (demand 2 98) 1 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r2 : subtotal 2 (demand 2 98) 2 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r3 : subtotal 2 (demand 2 98) 3 = 1588978 ∧ subtotal 2 (demand 2 98) 4 = 1450195 ∧ subtotal 2 (demand 2 98) 5 = 1312145 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r6 : subtotal 2 (demand 2 98) 6 = 1175060 ∧ subtotal 2 (demand 2 98) 7 = 1039292 ∧ subtotal 2 (demand 2 98) 8 = 905313 ∧ subtotal 2 (demand 2 98) 9 = 777490 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r10 : subtotal 2 (demand 2 98) 10 = 653077 ∧ subtotal 2 (demand 2 98) 11 = 536916 ∧ subtotal 2 (demand 2 98) 12 = 426317 ∧ subtotal 2 (demand 2 98) 13 = 326627 ∧ subtotal 2 (demand 2 98) 14 = 235220 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_3r15 : subtotal 2 (demand 2 98) 15 = 157986 ∧ subtotal 2 (demand 2 98) 16 = 0 ∧ subtotal 2 (demand 2 98) 17 = 0 ∧ subtotal 2 (demand 2 98) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_3 (d : ℕ) := ([2009205,1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_3 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 98) d = data2_3 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_3r0
  · exact data2_3r1
  · exact data2_3r2
  · exact data2_3r3.1
  · exact data2_3r3.2.1
  · exact data2_3r3.2.2
  · exact data2_3r6.1
  · exact data2_3r6.2.1
  · exact data2_3r6.2.2.1
  · exact data2_3r6.2.2.2
  · exact data2_3r10.1
  · exact data2_3r10.2.1
  · exact data2_3r10.2.2.1
  · exact data2_3r10.2.2.2.1
  · exact data2_3r10.2.2.2.2
  · exact data2_3r15.1
  · exact data2_3r15.2.1
  · exact data2_3r15.2.2.1
  · exact data2_3r15.2.2.2
private theorem calc2_3 : bill 2 98 = 16190618 := by
  rw [← fee_rows 2 98]
  refine Eq.trans (table 2 (demand 2 98) data2_3 test2_3) ?_
  decide +kernel
private theorem data2_4r0 : subtotal 2 (demand 2 97) 0 = 1958320 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r1 : subtotal 2 (demand 2 97) 1 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r2 : subtotal 2 (demand 2 97) 2 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r3 : subtotal 2 (demand 2 97) 3 = 1549140 ∧ subtotal 2 (demand 2 97) 4 = 1414092 ∧ subtotal 2 (demand 2 97) 5 = 1279760 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r6 : subtotal 2 (demand 2 97) 6 = 1146350 ∧ subtotal 2 (demand 2 97) 7 = 1014188 ∧ subtotal 2 (demand 2 97) 8 = 883720 ∧ subtotal 2 (demand 2 97) 9 = 759202 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r10 : subtotal 2 (demand 2 97) 10 = 637943 ∧ subtotal 2 (demand 2 97) 11 = 524671 ∧ subtotal 2 (demand 2 97) 12 = 416755 ∧ subtotal 2 (demand 2 97) 13 = 319429 ∧ subtotal 2 (demand 2 97) 14 = 230132 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_4r15 : subtotal 2 (demand 2 97) 15 = 154638 ∧ subtotal 2 (demand 2 97) 16 = 0 ∧ subtotal 2 (demand 2 97) 17 = 0 ∧ subtotal 2 (demand 2 97) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_4 (d : ℕ) := ([1958320,1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_4 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 97) d = data2_4 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_4r0
  · exact data2_4r1
  · exact data2_4r2
  · exact data2_4r3.1
  · exact data2_4r3.2.1
  · exact data2_4r3.2.2
  · exact data2_4r6.1
  · exact data2_4r6.2.1
  · exact data2_4r6.2.2.1
  · exact data2_4r6.2.2.2
  · exact data2_4r10.1
  · exact data2_4r10.2.1
  · exact data2_4r10.2.2.1
  · exact data2_4r10.2.2.2.1
  · exact data2_4r10.2.2.2.2
  · exact data2_4r15.1
  · exact data2_4r15.2.1
  · exact data2_4r15.2.2.1
  · exact data2_4r15.2.2.2
private theorem calc2_4 : bill 2 97 = 15794318 := by
  rw [← fee_rows 2 97]
  refine Eq.trans (table 2 (demand 2 97) data2_4 test2_4) ?_
  decide +kernel
private theorem data2_5r0 : subtotal 2 (demand 2 93) 0 = 1762140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r1 : subtotal 2 (demand 2 93) 1 = 1638818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r2 : subtotal 2 (demand 2 93) 2 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r3 : subtotal 2 (demand 2 93) 3 = 1395186 ∧ subtotal 2 (demand 2 93) 4 = 1274480 ∧ subtotal 2 (demand 2 93) 5 = 1154450 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r6 : subtotal 2 (demand 2 93) 6 = 1035198 ∧ subtotal 2 (demand 2 93) 7 = 916946 ∧ subtotal 2 (demand 2 93) 8 = 800036 ∧ subtotal 2 (demand 2 93) 9 = 688290 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r10 : subtotal 2 (demand 2 93) 10 = 579227 ∧ subtotal 2 (demand 2 93) 11 = 477131 ∧ subtotal 2 (demand 2 93) 12 = 379607 ∧ subtotal 2 (demand 2 93) 13 = 291447 ∧ subtotal 2 (demand 2 93) 14 = 210340 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data2_5r15 : subtotal 2 (demand 2 93) 15 = 141606 ∧ subtotal 2 (demand 2 93) 16 = 0 ∧ subtotal 2 (demand 2 93) 17 = 0 ∧ subtotal 2 (demand 2 93) 18 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data2_5 (d : ℕ) := ([1762140,1638818,1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test2_5 (d : ℕ) (hd : d<wt 2/3+1) : subtotal 2 (demand 2 93) d = data2_5 d := by
  change d < 19 at hd
  interval_cases d
  · exact data2_5r0
  · exact data2_5r1
  · exact data2_5r2
  · exact data2_5r3.1
  · exact data2_5r3.2.1
  · exact data2_5r3.2.2
  · exact data2_5r6.1
  · exact data2_5r6.2.1
  · exact data2_5r6.2.2.1
  · exact data2_5r6.2.2.2
  · exact data2_5r10.1
  · exact data2_5r10.2.1
  · exact data2_5r10.2.2.1
  · exact data2_5r10.2.2.2.1
  · exact data2_5r10.2.2.2.2
  · exact data2_5r15.1
  · exact data2_5r15.2.1
  · exact data2_5r15.2.2.1
  · exact data2_5r15.2.2.2
private theorem calc2_5 : bill 2 93 = 14261488 := by
  rw [← fee_rows 2 93]
  refine Eq.trans (table 2 (demand 2 93) data2_5 test2_5) ?_
  decide +kernel
theorem layer2 : size 2 = 4483690043202 ∧ total 2 = 17062323 := by
  refine ⟨calc2_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc2_1,calc2_2,calc2_3,calc2_4,calc2_5]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data3_0r0 : subtotal 3 (capacity 3) 0 = 571649534790 := by decide +kernel
private theorem data3_0r1 : subtotal 3 (capacity 3) 1 = 515631568338 := by decide +kernel
private theorem data3_0r2 : subtotal 3 (capacity 3) 2 = 461836951482 := by decide +kernel
private theorem data3_0r3 : subtotal 3 (capacity 3) 3 = 410342905056 ∧ subtotal 3 (capacity 3) 4 = 361226649894 ∧ subtotal 3 (capacity 3) 5 = 314565406830 := by decide +kernel
private theorem data3_0r6 : subtotal 3 (capacity 3) 6 = 270436396698 ∧ subtotal 3 (capacity 3) 7 = 228916840332 ∧ subtotal 3 (capacity 3) 8 = 190930087650 ∧ subtotal 3 (capacity 3) 9 = 155722248084 := by decide +kernel
private theorem data3_0r10 : subtotal 3 (capacity 3) 10 = 124231821336 ∧ subtotal 3 (capacity 3) 11 = 95690163360 ∧ subtotal 3 (capacity 3) 12 = 71051355630 ∧ subtotal 3 (capacity 3) 13 = 49533789312 ∧ subtotal 3 (capacity 3) 14 = 32110694406 := by decide +kernel
private theorem data3_0r15 : subtotal 3 (capacity 3) 15 = 0 ∧ subtotal 3 (capacity 3) 16 = 0 ∧ subtotal 3 (capacity 3) 17 = 0 := by decide +kernel
private def data3_0 (d : ℕ) := ([571649534790,515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_0 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (capacity 3) d = data3_0 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_0r0
  · exact data3_0r1
  · exact data3_0r2
  · exact data3_0r3.1
  · exact data3_0r3.2.1
  · exact data3_0r3.2.2
  · exact data3_0r6.1
  · exact data3_0r6.2.1
  · exact data3_0r6.2.2.1
  · exact data3_0r6.2.2.2
  · exact data3_0r10.1
  · exact data3_0r10.2.1
  · exact data3_0r10.2.2.1
  · exact data3_0r10.2.2.2.1
  · exact data3_0r10.2.2.2.2
  · exact data3_0r15.1
  · exact data3_0r15.2.1
  · exact data3_0r15.2.2
private theorem calc3_0 : size 3 = 3853876413198 := by
  rw [← col_rows 3]
  refine Eq.trans (table 3 (capacity 3) data3_0 test3_0) ?_
  decide +kernel
private theorem data3_1r0 : subtotal 3 (demand 3 87) 0 = 1385862 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r1 : subtotal 3 (demand 3 87) 1 = 1282750 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r2 : subtotal 3 (demand 3 87) 2 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r3 : subtotal 3 (demand 3 87) 3 = 1079754 ∧ subtotal 3 (demand 3 87) 4 = 979402 ∧ subtotal 3 (demand 3 87) 5 = 879702 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r6 : subtotal 3 (demand 3 87) 6 = 780720 ∧ subtotal 3 (demand 3 87) 7 = 682642 ∧ subtotal 3 (demand 3 87) 8 = 588669 ∧ subtotal 3 (demand 3 87) 9 = 496613 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r10 : subtotal 3 (demand 3 87) 10 = 410141 ∧ subtotal 3 (demand 3 87) 11 = 327185 ∧ subtotal 3 (demand 3 87) 12 = 251904 ∧ subtotal 3 (demand 3 87) 13 = 182332 ∧ subtotal 3 (demand 3 87) 14 = 123138 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_1r15 : subtotal 3 (demand 3 87) 15 = 0 ∧ subtotal 3 (demand 3 87) 16 = 0 ∧ subtotal 3 (demand 3 87) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_1 (d : ℕ) := ([1385862,1282750,1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_1 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 87) d = data3_1 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_1r0
  · exact data3_1r1
  · exact data3_1r2
  · exact data3_1r3.1
  · exact data3_1r3.2.1
  · exact data3_1r3.2.2
  · exact data3_1r6.1
  · exact data3_1r6.2.1
  · exact data3_1r6.2.2.1
  · exact data3_1r6.2.2.2
  · exact data3_1r10.1
  · exact data3_1r10.2.1
  · exact data3_1r10.2.2.1
  · exact data3_1r10.2.2.2.1
  · exact data3_1r10.2.2.2.2
  · exact data3_1r15.1
  · exact data3_1r15.2.1
  · exact data3_1r15.2.2
private theorem calc3_1 : bill 3 87 = 10631626 := by
  rw [← fee_rows 3 87]
  refine Eq.trans (table 3 (demand 3 87) data3_1 test3_1) ?_
  decide +kernel
private theorem data3_2r0 : subtotal 3 (demand 3 102) 0 = 2064225 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r1 : subtotal 3 (demand 3 102) 1 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r2 : subtotal 3 (demand 3 102) 2 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r3 : subtotal 3 (demand 3 102) 3 = 1599444 ∧ subtotal 3 (demand 3 102) 4 = 1445935 ∧ subtotal 3 (demand 3 102) 5 = 1293595 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r6 : subtotal 3 (demand 3 102) 6 = 1142880 ∧ subtotal 3 (demand 3 102) 7 = 994366 ∧ subtotal 3 (demand 3 102) 8 = 852874 ∧ subtotal 3 (demand 3 102) 9 = 715428 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r10 : subtotal 3 (demand 3 102) 10 = 587336 ∧ subtotal 3 (demand 3 102) 11 = 465665 ∧ subtotal 3 (demand 3 102) 12 = 356229 ∧ subtotal 3 (demand 3 102) 13 = 256132 ∧ subtotal 3 (demand 3 102) 14 = 171738 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_2r15 : subtotal 3 (demand 3 102) 15 = 0 ∧ subtotal 3 (demand 3 102) 16 = 0 ∧ subtotal 3 (demand 3 102) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_2 (d : ℕ) := ([2064225,1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_2 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 102) d = data3_2 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_2r0
  · exact data3_2r1
  · exact data3_2r2
  · exact data3_2r3.1
  · exact data3_2r3.2.1
  · exact data3_2r3.2.2
  · exact data3_2r6.1
  · exact data3_2r6.2.1
  · exact data3_2r6.2.2.1
  · exact data3_2r6.2.2.2
  · exact data3_2r10.1
  · exact data3_2r10.2.1
  · exact data3_2r10.2.2.1
  · exact data3_2r10.2.2.2.1
  · exact data3_2r10.2.2.2.2
  · exact data3_2r15.1
  · exact data3_2r15.2.1
  · exact data3_2r15.2.2
private theorem calc3_2 : bill 3 102 = 15608378 := by
  rw [← fee_rows 3 102]
  refine Eq.trans (table 3 (demand 3 102) data3_2 test3_2) ?_
  decide +kernel
private theorem data3_3r0 : subtotal 3 (demand 3 98) 0 = 1868415 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r1 : subtotal 3 (demand 3 98) 1 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r2 : subtotal 3 (demand 3 98) 2 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r3 : subtotal 3 (demand 3 98) 3 = 1450195 ∧ subtotal 3 (demand 3 98) 4 = 1312145 ∧ subtotal 3 (demand 3 98) 5 = 1175060 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r6 : subtotal 3 (demand 3 98) 6 = 1039292 ∧ subtotal 3 (demand 3 98) 7 = 905313 ∧ subtotal 3 (demand 3 98) 8 = 777490 ∧ subtotal 3 (demand 3 98) 9 = 653077 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r10 : subtotal 3 (demand 3 98) 10 = 536916 ∧ subtotal 3 (demand 3 98) 11 = 426317 ∧ subtotal 3 (demand 3 98) 12 = 326627 ∧ subtotal 3 (demand 3 98) 13 = 235220 ∧ subtotal 3 (demand 3 98) 14 = 157986 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_3r15 : subtotal 3 (demand 3 98) 15 = 0 ∧ subtotal 3 (demand 3 98) 16 = 0 ∧ subtotal 3 (demand 3 98) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_3 (d : ℕ) := ([1868415,1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_3 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 98) d = data3_3 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_3r0
  · exact data3_3r1
  · exact data3_3r2
  · exact data3_3r3.1
  · exact data3_3r3.2.1
  · exact data3_3r3.2.2
  · exact data3_3r6.1
  · exact data3_3r6.2.1
  · exact data3_3r6.2.2.1
  · exact data3_3r6.2.2.2
  · exact data3_3r10.1
  · exact data3_3r10.2.1
  · exact data3_3r10.2.2.1
  · exact data3_3r10.2.2.2.1
  · exact data3_3r10.2.2.2.2
  · exact data3_3r15.1
  · exact data3_3r15.2.1
  · exact data3_3r15.2.2
private theorem calc3_3 : bill 3 98 = 14181413 := by
  rw [← fee_rows 3 98]
  refine Eq.trans (table 3 (demand 3 98) data3_3 test3_3) ?_
  decide +kernel
private theorem data3_4r0 : subtotal 3 (demand 3 97) 0 = 1821160 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r1 : subtotal 3 (demand 3 97) 1 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r2 : subtotal 3 (demand 3 97) 2 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r3 : subtotal 3 (demand 3 97) 3 = 1414092 ∧ subtotal 3 (demand 3 97) 4 = 1279760 ∧ subtotal 3 (demand 3 97) 5 = 1146350 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r6 : subtotal 3 (demand 3 97) 6 = 1014188 ∧ subtotal 3 (demand 3 97) 7 = 883720 ∧ subtotal 3 (demand 3 97) 8 = 759202 ∧ subtotal 3 (demand 3 97) 9 = 637943 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r10 : subtotal 3 (demand 3 97) 10 = 524671 ∧ subtotal 3 (demand 3 97) 11 = 416755 ∧ subtotal 3 (demand 3 97) 12 = 319429 ∧ subtotal 3 (demand 3 97) 13 = 230132 ∧ subtotal 3 (demand 3 97) 14 = 154638 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_4r15 : subtotal 3 (demand 3 97) 15 = 0 ∧ subtotal 3 (demand 3 97) 16 = 0 ∧ subtotal 3 (demand 3 97) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_4 (d : ℕ) := ([1821160,1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_4 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 97) d = data3_4 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_4r0
  · exact data3_4r1
  · exact data3_4r2
  · exact data3_4r3.1
  · exact data3_4r3.2.1
  · exact data3_4r3.2.2
  · exact data3_4r6.1
  · exact data3_4r6.2.1
  · exact data3_4r6.2.2.1
  · exact data3_4r6.2.2.2
  · exact data3_4r10.1
  · exact data3_4r10.2.1
  · exact data3_4r10.2.2.1
  · exact data3_4r10.2.2.2.1
  · exact data3_4r10.2.2.2.2
  · exact data3_4r15.1
  · exact data3_4r15.2.1
  · exact data3_4r15.2.2
private theorem calc3_4 : bill 3 97 = 13835998 := by
  rw [← fee_rows 3 97]
  refine Eq.trans (table 3 (demand 3 97) data3_4 test3_4) ?_
  decide +kernel
private theorem data3_5r0 : subtotal 3 (demand 3 93) 0 = 1638818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r1 : subtotal 3 (demand 3 93) 1 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r2 : subtotal 3 (demand 3 93) 2 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r3 : subtotal 3 (demand 3 93) 3 = 1274480 ∧ subtotal 3 (demand 3 93) 4 = 1154450 ∧ subtotal 3 (demand 3 93) 5 = 1035198 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r6 : subtotal 3 (demand 3 93) 6 = 916946 ∧ subtotal 3 (demand 3 93) 7 = 800036 ∧ subtotal 3 (demand 3 93) 8 = 688290 ∧ subtotal 3 (demand 3 93) 9 = 579227 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r10 : subtotal 3 (demand 3 93) 10 = 477131 ∧ subtotal 3 (demand 3 93) 11 = 379607 ∧ subtotal 3 (demand 3 93) 12 = 291447 ∧ subtotal 3 (demand 3 93) 13 = 210340 ∧ subtotal 3 (demand 3 93) 14 = 141606 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_5r15 : subtotal 3 (demand 3 93) 15 = 0 ∧ subtotal 3 (demand 3 93) 16 = 0 ∧ subtotal 3 (demand 3 93) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_5 (d : ℕ) := ([1638818,1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_5 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 93) d = data3_5 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_5r0
  · exact data3_5r1
  · exact data3_5r2
  · exact data3_5r3.1
  · exact data3_5r3.2.1
  · exact data3_5r3.2.2
  · exact data3_5r6.1
  · exact data3_5r6.2.1
  · exact data3_5r6.2.2.1
  · exact data3_5r6.2.2.2
  · exact data3_5r10.1
  · exact data3_5r10.2.1
  · exact data3_5r10.2.2.1
  · exact data3_5r10.2.2.2.1
  · exact data3_5r10.2.2.2.2
  · exact data3_5r15.1
  · exact data3_5r15.2.1
  · exact data3_5r15.2.2
private theorem calc3_5 : bill 3 93 = 12499348 := by
  rw [← fee_rows 3 93]
  refine Eq.trans (table 3 (demand 3 93) data3_5 test3_5) ?_
  decide +kernel
private theorem data3_6r0 : subtotal 3 (demand 3 92) 0 = 1594920 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r1 : subtotal 3 (demand 3 92) 1 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r2 : subtotal 3 (demand 3 92) 2 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r3 : subtotal 3 (demand 3 92) 3 = 1240789 ∧ subtotal 3 (demand 3 92) 4 = 1124190 ∧ subtotal 3 (demand 3 92) 5 = 1008340 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r6 : subtotal 3 (demand 3 92) 6 = 893435 ∧ subtotal 3 (demand 3 92) 7 = 779791 ∧ subtotal 3 (demand 3 92) 8 = 671124 ∧ subtotal 3 (demand 3 92) 9 = 565003 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r10 : subtotal 3 (demand 3 92) 10 = 465606 ∧ subtotal 3 (demand 3 92) 11 = 370595 ∧ subtotal 3 (demand 3 92) 12 = 284654 ∧ subtotal 3 (demand 3 92) 13 = 205532 ∧ subtotal 3 (demand 3 92) 14 = 138438 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_6r15 : subtotal 3 (demand 3 92) 15 = 0 ∧ subtotal 3 (demand 3 92) 16 = 0 ∧ subtotal 3 (demand 3 92) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_6 (d : ℕ) := ([1594920,1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_6 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 92) d = data3_6 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_6r0
  · exact data3_6r1
  · exact data3_6r2
  · exact data3_6r3.1
  · exact data3_6r3.2.1
  · exact data3_6r3.2.2
  · exact data3_6r6.1
  · exact data3_6r6.2.1
  · exact data3_6r6.2.2.1
  · exact data3_6r6.2.2.2
  · exact data3_6r10.1
  · exact data3_6r10.2.1
  · exact data3_6r10.2.2.1
  · exact data3_6r10.2.2.2.1
  · exact data3_6r10.2.2.2.2
  · exact data3_6r15.1
  · exact data3_6r15.2.1
  · exact data3_6r15.2.2
private theorem calc3_6 : bill 3 92 = 12176528 := by
  rw [← fee_rows 3 92]
  refine Eq.trans (table 3 (demand 3 92) data3_6 test3_6) ?_
  decide +kernel
private theorem data3_7r0 : subtotal 3 (demand 3 88) 0 = 1426280 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r1 : subtotal 3 (demand 3 88) 1 = 1320157 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r2 : subtotal 3 (demand 3 88) 2 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r3 : subtotal 3 (demand 3 88) 3 = 1110970 ∧ subtotal 3 (demand 3 88) 4 = 1007490 ∧ subtotal 3 (demand 3 88) 5 = 904675 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r6 : subtotal 3 (demand 3 88) 6 = 802617 ∧ subtotal 3 (demand 3 88) 7 = 701528 ∧ subtotal 3 (demand 3 88) 8 = 604710 ∧ subtotal 3 (demand 3 88) 9 = 509927 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r10 : subtotal 3 (demand 3 88) 10 = 420946 ∧ subtotal 3 (demand 3 88) 11 = 335647 ∧ subtotal 3 (demand 3 88) 12 = 258292 ∧ subtotal 3 (demand 3 88) 13 = 186860 ∧ subtotal 3 (demand 3 88) 14 = 126126 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data3_7r15 : subtotal 3 (demand 3 88) 15 = 0 ∧ subtotal 3 (demand 3 88) 16 = 0 ∧ subtotal 3 (demand 3 88) 17 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data3_7 (d : ℕ) := ([1426280,1320157,1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test3_7 (d : ℕ) (hd : d<wt 3/3+1) : subtotal 3 (demand 3 88) d = data3_7 d := by
  change d < 18 at hd
  interval_cases d
  · exact data3_7r0
  · exact data3_7r1
  · exact data3_7r2
  · exact data3_7r3.1
  · exact data3_7r3.2.1
  · exact data3_7r3.2.2
  · exact data3_7r6.1
  · exact data3_7r6.2.1
  · exact data3_7r6.2.2.1
  · exact data3_7r6.2.2.2
  · exact data3_7r10.1
  · exact data3_7r10.2.1
  · exact data3_7r10.2.2.1
  · exact data3_7r10.2.2.2.1
  · exact data3_7r10.2.2.2.2
  · exact data3_7r15.1
  · exact data3_7r15.2.1
  · exact data3_7r15.2.2
private theorem calc3_7 : bill 3 88 = 10931368 := by
  rw [← fee_rows 3 88]
  refine Eq.trans (table 3 (demand 3 88) data3_7 test3_7) ?_
  decide +kernel
theorem layer3 : size 3 = 3853876413198 ∧ total 3 = 14640401 := by
  refine ⟨calc3_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc3_1,calc3_2,calc3_3,calc3_4,calc3_5,calc3_6,calc3_7]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data4_0r0 : subtotal 4 (capacity 4) 0 = 515631568338 := by decide +kernel
private theorem data4_0r1 : subtotal 4 (capacity 4) 1 = 461836951482 := by decide +kernel
private theorem data4_0r2 : subtotal 4 (capacity 4) 2 = 410342905056 := by decide +kernel
private theorem data4_0r3 : subtotal 4 (capacity 4) 3 = 361226649894 ∧ subtotal 4 (capacity 4) 4 = 314565406830 ∧ subtotal 4 (capacity 4) 5 = 270436396698 := by decide +kernel
private theorem data4_0r6 : subtotal 4 (capacity 4) 6 = 228916840332 ∧ subtotal 4 (capacity 4) 7 = 190930087650 ∧ subtotal 4 (capacity 4) 8 = 155722248084 ∧ subtotal 4 (capacity 4) 9 = 124231821336 := by decide +kernel
private theorem data4_0r10 : subtotal 4 (capacity 4) 10 = 95690163360 ∧ subtotal 4 (capacity 4) 11 = 71051355630 ∧ subtotal 4 (capacity 4) 12 = 49533789312 ∧ subtotal 4 (capacity 4) 13 = 32110694406 ∧ subtotal 4 (capacity 4) 14 = 0 := by decide +kernel
private theorem data4_0r15 : subtotal 4 (capacity 4) 15 = 0 ∧ subtotal 4 (capacity 4) 16 = 0 := by decide +kernel
private def data4_0 (d : ℕ) := ([515631568338,461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_0 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (capacity 4) d = data4_0 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_0r0
  · exact data4_0r1
  · exact data4_0r2
  · exact data4_0r3.1
  · exact data4_0r3.2.1
  · exact data4_0r3.2.2
  · exact data4_0r6.1
  · exact data4_0r6.2.1
  · exact data4_0r6.2.2.1
  · exact data4_0r6.2.2.2
  · exact data4_0r10.1
  · exact data4_0r10.2.1
  · exact data4_0r10.2.2.1
  · exact data4_0r10.2.2.2.1
  · exact data4_0r10.2.2.2.2
  · exact data4_0r15.1
  · exact data4_0r15.2
private theorem calc4_0 : size 4 = 3282226878408 := by
  rw [← col_rows 4]
  refine Eq.trans (table 4 (capacity 4) data4_0 test4_0) ?_
  decide +kernel
private theorem data4_1r0 : subtotal 4 (demand 4 82) 0 = 1105080 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r1 : subtotal 4 (demand 4 82) 1 = 1017536 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r2 : subtotal 4 (demand 4 82) 2 = 931109 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r3 : subtotal 4 (demand 4 82) 3 = 845495 ∧ subtotal 4 (demand 4 82) 4 = 760510 ∧ subtotal 4 (demand 4 82) 5 = 676090 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r6 : subtotal 4 (demand 4 82) 6 = 592292 ∧ subtotal 4 (demand 4 82) 7 = 511839 ∧ subtotal 4 (demand 4 82) 8 = 432773 ∧ subtotal 4 (demand 4 82) 9 = 358276 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r10 : subtotal 4 (demand 4 82) 10 = 286525 ∧ subtotal 4 (demand 4 82) 11 = 221179 ∧ subtotal 4 (demand 4 82) 12 = 160532 ∧ subtotal 4 (demand 4 82) 13 = 108738 ∧ subtotal 4 (demand 4 82) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_1r15 : subtotal 4 (demand 4 82) 15 = 0 ∧ subtotal 4 (demand 4 82) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_1 (d : ℕ) := ([1105080,1017536,931109,845495,760510,676090,592292,511839,432773,358276,286525,221179,160532,108738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_1 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 82) d = data4_1 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_1r0
  · exact data4_1r1
  · exact data4_1r2
  · exact data4_1r3.1
  · exact data4_1r3.2.1
  · exact data4_1r3.2.2
  · exact data4_1r6.1
  · exact data4_1r6.2.1
  · exact data4_1r6.2.2.1
  · exact data4_1r6.2.2.2
  · exact data4_1r10.1
  · exact data4_1r10.2.1
  · exact data4_1r10.2.2.1
  · exact data4_1r10.2.2.2.1
  · exact data4_1r10.2.2.2.2
  · exact data4_1r15.1
  · exact data4_1r15.2
private theorem calc4_1 : bill 4 82 = 8007974 := by
  rw [← fee_rows 4 82]
  refine Eq.trans (table 4 (demand 4 82) data4_1 test4_1) ?_
  decide +kernel
private theorem data4_2r0 : subtotal 4 (demand 4 102) 0 = 1908745 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r1 : subtotal 4 (demand 4 102) 1 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r2 : subtotal 4 (demand 4 102) 2 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r3 : subtotal 4 (demand 4 102) 3 = 1445935 ∧ subtotal 4 (demand 4 102) 4 = 1293595 ∧ subtotal 4 (demand 4 102) 5 = 1142880 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r6 : subtotal 4 (demand 4 102) 6 = 994366 ∧ subtotal 4 (demand 4 102) 7 = 852874 ∧ subtotal 4 (demand 4 102) 8 = 715428 ∧ subtotal 4 (demand 4 102) 9 = 587336 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r10 : subtotal 4 (demand 4 102) 10 = 465665 ∧ subtotal 4 (demand 4 102) 11 = 356229 ∧ subtotal 4 (demand 4 102) 12 = 256132 ∧ subtotal 4 (demand 4 102) 13 = 171738 ∧ subtotal 4 (demand 4 102) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_2r15 : subtotal 4 (demand 4 102) 15 = 0 ∧ subtotal 4 (demand 4 102) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_2 (d : ℕ) := ([1908745,1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_2 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 102) d = data4_2 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_2r0
  · exact data4_2r1
  · exact data4_2r2
  · exact data4_2r3.1
  · exact data4_2r3.2.1
  · exact data4_2r3.2.2
  · exact data4_2r6.1
  · exact data4_2r6.2.1
  · exact data4_2r6.2.2.1
  · exact data4_2r6.2.2.2
  · exact data4_2r10.1
  · exact data4_2r10.2.1
  · exact data4_2r10.2.2.1
  · exact data4_2r10.2.2.2.1
  · exact data4_2r10.2.2.2.2
  · exact data4_2r15.1
  · exact data4_2r15.2
private theorem calc4_2 : bill 4 102 = 13544153 := by
  rw [← fee_rows 4 102]
  refine Eq.trans (table 4 (demand 4 102) data4_2 test4_2) ?_
  decide +kernel
private theorem data4_3r0 : subtotal 4 (demand 4 98) 0 = 1728382 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r1 : subtotal 4 (demand 4 98) 1 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r2 : subtotal 4 (demand 4 98) 2 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r3 : subtotal 4 (demand 4 98) 3 = 1312145 ∧ subtotal 4 (demand 4 98) 4 = 1175060 ∧ subtotal 4 (demand 4 98) 5 = 1039292 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r6 : subtotal 4 (demand 4 98) 6 = 905313 ∧ subtotal 4 (demand 4 98) 7 = 777490 ∧ subtotal 4 (demand 4 98) 8 = 653077 ∧ subtotal 4 (demand 4 98) 9 = 536916 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r10 : subtotal 4 (demand 4 98) 10 = 426317 ∧ subtotal 4 (demand 4 98) 11 = 326627 ∧ subtotal 4 (demand 4 98) 12 = 235220 ∧ subtotal 4 (demand 4 98) 13 = 157986 ∧ subtotal 4 (demand 4 98) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_3r15 : subtotal 4 (demand 4 98) 15 = 0 ∧ subtotal 4 (demand 4 98) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_3 (d : ℕ) := ([1728382,1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_3 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 98) d = data4_3 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_3r0
  · exact data4_3r1
  · exact data4_3r2
  · exact data4_3r3.1
  · exact data4_3r3.2.1
  · exact data4_3r3.2.2
  · exact data4_3r6.1
  · exact data4_3r6.2.1
  · exact data4_3r6.2.2.1
  · exact data4_3r6.2.2.2
  · exact data4_3r10.1
  · exact data4_3r10.2.1
  · exact data4_3r10.2.2.1
  · exact data4_3r10.2.2.2.1
  · exact data4_3r10.2.2.2.2
  · exact data4_3r15.1
  · exact data4_3r15.2
private theorem calc4_3 : bill 4 98 = 12312998 := by
  rw [← fee_rows 4 98]
  refine Eq.trans (table 4 (demand 4 98) data4_3 test4_3) ?_
  decide +kernel
private theorem data4_4r0 : subtotal 4 (demand 4 97) 0 = 1684818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r1 : subtotal 4 (demand 4 97) 1 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r2 : subtotal 4 (demand 4 97) 2 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r3 : subtotal 4 (demand 4 97) 3 = 1279760 ∧ subtotal 4 (demand 4 97) 4 = 1146350 ∧ subtotal 4 (demand 4 97) 5 = 1014188 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r6 : subtotal 4 (demand 4 97) 6 = 883720 ∧ subtotal 4 (demand 4 97) 7 = 759202 ∧ subtotal 4 (demand 4 97) 8 = 637943 ∧ subtotal 4 (demand 4 97) 9 = 524671 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r10 : subtotal 4 (demand 4 97) 10 = 416755 ∧ subtotal 4 (demand 4 97) 11 = 319429 ∧ subtotal 4 (demand 4 97) 12 = 230132 ∧ subtotal 4 (demand 4 97) 13 = 154638 ∧ subtotal 4 (demand 4 97) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_4r15 : subtotal 4 (demand 4 97) 15 = 0 ∧ subtotal 4 (demand 4 97) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_4 (d : ℕ) := ([1684818,1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_4 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 97) d = data4_4 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_4r0
  · exact data4_4r1
  · exact data4_4r2
  · exact data4_4r3.1
  · exact data4_4r3.2.1
  · exact data4_4r3.2.2
  · exact data4_4r6.1
  · exact data4_4r6.2.1
  · exact data4_4r6.2.2.1
  · exact data4_4r6.2.2.2
  · exact data4_4r10.1
  · exact data4_4r10.2.1
  · exact data4_4r10.2.2.1
  · exact data4_4r10.2.2.2.1
  · exact data4_4r10.2.2.2.2
  · exact data4_4r15.1
  · exact data4_4r15.2
private theorem calc4_4 : bill 4 97 = 12014838 := by
  rw [← fee_rows 4 97]
  refine Eq.trans (table 4 (demand 4 97) data4_4 test4_4) ?_
  decide +kernel
private theorem data4_5r0 : subtotal 4 (demand 4 93) 0 = 1516586 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r1 : subtotal 4 (demand 4 93) 1 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r2 : subtotal 4 (demand 4 93) 2 = 1274480 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r3 : subtotal 4 (demand 4 93) 3 = 1154450 ∧ subtotal 4 (demand 4 93) 4 = 1035198 ∧ subtotal 4 (demand 4 93) 5 = 916946 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r6 : subtotal 4 (demand 4 93) 6 = 800036 ∧ subtotal 4 (demand 4 93) 7 = 688290 ∧ subtotal 4 (demand 4 93) 8 = 579227 ∧ subtotal 4 (demand 4 93) 9 = 477131 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r10 : subtotal 4 (demand 4 93) 10 = 379607 ∧ subtotal 4 (demand 4 93) 11 = 291447 ∧ subtotal 4 (demand 4 93) 12 = 210340 ∧ subtotal 4 (demand 4 93) 13 = 141606 ∧ subtotal 4 (demand 4 93) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_5r15 : subtotal 4 (demand 4 93) 15 = 0 ∧ subtotal 4 (demand 4 93) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_5 (d : ℕ) := ([1516586,1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_5 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 93) d = data4_5 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_5r0
  · exact data4_5r1
  · exact data4_5r2
  · exact data4_5r3.1
  · exact data4_5r3.2.1
  · exact data4_5r3.2.2
  · exact data4_5r6.1
  · exact data4_5r6.2.1
  · exact data4_5r6.2.2.1
  · exact data4_5r6.2.2.2
  · exact data4_5r10.1
  · exact data4_5r10.2.1
  · exact data4_5r10.2.2.1
  · exact data4_5r10.2.2.2.1
  · exact data4_5r10.2.2.2.2
  · exact data4_5r15.1
  · exact data4_5r15.2
private theorem calc4_5 : bill 4 93 = 10860530 := by
  rw [← fee_rows 4 93]
  refine Eq.trans (table 4 (demand 4 93) data4_5 test4_5) ?_
  decide +kernel
private theorem data4_6r0 : subtotal 4 (demand 4 92) 0 = 1476050 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r1 : subtotal 4 (demand 4 92) 1 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r2 : subtotal 4 (demand 4 92) 2 = 1240789 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r3 : subtotal 4 (demand 4 92) 3 = 1124190 ∧ subtotal 4 (demand 4 92) 4 = 1008340 ∧ subtotal 4 (demand 4 92) 5 = 893435 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r6 : subtotal 4 (demand 4 92) 6 = 779791 ∧ subtotal 4 (demand 4 92) 7 = 671124 ∧ subtotal 4 (demand 4 92) 8 = 565003 ∧ subtotal 4 (demand 4 92) 9 = 465606 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r10 : subtotal 4 (demand 4 92) 10 = 370595 ∧ subtotal 4 (demand 4 92) 11 = 284654 ∧ subtotal 4 (demand 4 92) 12 = 205532 ∧ subtotal 4 (demand 4 92) 13 = 138438 ∧ subtotal 4 (demand 4 92) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_6r15 : subtotal 4 (demand 4 92) 15 = 0 ∧ subtotal 4 (demand 4 92) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_6 (d : ℕ) := ([1476050,1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_6 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 92) d = data4_6 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_6r0
  · exact data4_6r1
  · exact data4_6r2
  · exact data4_6r3.1
  · exact data4_6r3.2.1
  · exact data4_6r3.2.2
  · exact data4_6r6.1
  · exact data4_6r6.2.1
  · exact data4_6r6.2.2.1
  · exact data4_6r6.2.2.2
  · exact data4_6r10.1
  · exact data4_6r10.2.1
  · exact data4_6r10.2.2.1
  · exact data4_6r10.2.2.2.1
  · exact data4_6r10.2.2.2.2
  · exact data4_6r15.1
  · exact data4_6r15.2
private theorem calc4_6 : bill 4 92 = 10581608 := by
  rw [← fee_rows 4 92]
  refine Eq.trans (table 4 (demand 4 92) data4_6 test4_6) ?_
  decide +kernel
private theorem data4_7r0 : subtotal 4 (demand 4 88) 0 = 1320157 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r1 : subtotal 4 (demand 4 88) 1 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r2 : subtotal 4 (demand 4 88) 2 = 1110970 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r3 : subtotal 4 (demand 4 88) 3 = 1007490 ∧ subtotal 4 (demand 4 88) 4 = 904675 ∧ subtotal 4 (demand 4 88) 5 = 802617 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r6 : subtotal 4 (demand 4 88) 6 = 701528 ∧ subtotal 4 (demand 4 88) 7 = 604710 ∧ subtotal 4 (demand 4 88) 8 = 509927 ∧ subtotal 4 (demand 4 88) 9 = 420946 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r10 : subtotal 4 (demand 4 88) 10 = 335647 ∧ subtotal 4 (demand 4 88) 11 = 258292 ∧ subtotal 4 (demand 4 88) 12 = 186860 ∧ subtotal 4 (demand 4 88) 13 = 126126 ∧ subtotal 4 (demand 4 88) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_7r15 : subtotal 4 (demand 4 88) 15 = 0 ∧ subtotal 4 (demand 4 88) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_7 (d : ℕ) := ([1320157,1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_7 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 88) d = data4_7 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_7r0
  · exact data4_7r1
  · exact data4_7r2
  · exact data4_7r3.1
  · exact data4_7r3.2.1
  · exact data4_7r3.2.2
  · exact data4_7r6.1
  · exact data4_7r6.2.1
  · exact data4_7r6.2.2.1
  · exact data4_7r6.2.2.2
  · exact data4_7r10.1
  · exact data4_7r10.2.1
  · exact data4_7r10.2.2.1
  · exact data4_7r10.2.2.2.1
  · exact data4_7r10.2.2.2.2
  · exact data4_7r15.1
  · exact data4_7r15.2
private theorem calc4_7 : bill 4 88 = 9505088 := by
  rw [← fee_rows 4 88]
  refine Eq.trans (table 4 (demand 4 88) data4_7 test4_7) ?_
  decide +kernel
private theorem data4_8r0 : subtotal 4 (demand 4 87) 0 = 1282750 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r1 : subtotal 4 (demand 4 87) 1 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r2 : subtotal 4 (demand 4 87) 2 = 1079754 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r3 : subtotal 4 (demand 4 87) 3 = 979402 ∧ subtotal 4 (demand 4 87) 4 = 879702 ∧ subtotal 4 (demand 4 87) 5 = 780720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r6 : subtotal 4 (demand 4 87) 6 = 682642 ∧ subtotal 4 (demand 4 87) 7 = 588669 ∧ subtotal 4 (demand 4 87) 8 = 496613 ∧ subtotal 4 (demand 4 87) 9 = 410141 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r10 : subtotal 4 (demand 4 87) 10 = 327185 ∧ subtotal 4 (demand 4 87) 11 = 251904 ∧ subtotal 4 (demand 4 87) 12 = 182332 ∧ subtotal 4 (demand 4 87) 13 = 123138 ∧ subtotal 4 (demand 4 87) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_8r15 : subtotal 4 (demand 4 87) 15 = 0 ∧ subtotal 4 (demand 4 87) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_8 (d : ℕ) := ([1282750,1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_8 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 87) d = data4_8 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_8r0
  · exact data4_8r1
  · exact data4_8r2
  · exact data4_8r3.1
  · exact data4_8r3.2.1
  · exact data4_8r3.2.2
  · exact data4_8r6.1
  · exact data4_8r6.2.1
  · exact data4_8r6.2.2.1
  · exact data4_8r6.2.2.2
  · exact data4_8r10.1
  · exact data4_8r10.2.1
  · exact data4_8r10.2.2.1
  · exact data4_8r10.2.2.2.1
  · exact data4_8r10.2.2.2.2
  · exact data4_8r15.1
  · exact data4_8r15.2
private theorem calc4_8 : bill 4 87 = 9245764 := by
  rw [← fee_rows 4 87]
  refine Eq.trans (table 4 (demand 4 87) data4_8 test4_8) ?_
  decide +kernel
private theorem data4_9r0 : subtotal 4 (demand 4 83) 0 = 1139358 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r1 : subtotal 4 (demand 4 83) 1 = 1049068 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r2 : subtotal 4 (demand 4 83) 2 = 959842 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r3 : subtotal 4 (demand 4 83) 3 = 871402 ∧ subtotal 4 (demand 4 83) 4 = 783590 ∧ subtotal 4 (demand 4 83) 5 = 696368 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r6 : subtotal 4 (demand 4 83) 6 = 609818 ∧ subtotal 4 (demand 4 83) 7 = 526755 ∧ subtotal 4 (demand 4 83) 8 = 445177 ∧ subtotal 4 (demand 4 83) 9 = 368361 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r10 : subtotal 4 (demand 4 83) 10 = 294437 ∧ subtotal 4 (demand 4 83) 11 = 227162 ∧ subtotal 4 (demand 4 83) 12 = 164780 ∧ subtotal 4 (demand 4 83) 13 = 111546 ∧ subtotal 4 (demand 4 83) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data4_9r15 : subtotal 4 (demand 4 83) 15 = 0 ∧ subtotal 4 (demand 4 83) 16 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data4_9 (d : ℕ) := ([1139358,1049068,959842,871402,783590,696368,609818,526755,445177,368361,294437,227162,164780,111546,0,0,0] : List ℕ)[d]?.getD 0
private theorem test4_9 (d : ℕ) (hd : d<wt 4/3+1) : subtotal 4 (demand 4 83) d = data4_9 d := by
  change d < 17 at hd
  interval_cases d
  · exact data4_9r0
  · exact data4_9r1
  · exact data4_9r2
  · exact data4_9r3.1
  · exact data4_9r3.2.1
  · exact data4_9r3.2.2
  · exact data4_9r6.1
  · exact data4_9r6.2.1
  · exact data4_9r6.2.2.1
  · exact data4_9r6.2.2.2
  · exact data4_9r10.1
  · exact data4_9r10.2.1
  · exact data4_9r10.2.2.1
  · exact data4_9r10.2.2.2.1
  · exact data4_9r10.2.2.2.2
  · exact data4_9r15.1
  · exact data4_9r15.2
private theorem calc4_9 : bill 4 83 = 8247664 := by
  rw [← fee_rows 4 83]
  refine Eq.trans (table 4 (demand 4 83) data4_9 test4_9) ?_
  decide +kernel
theorem layer4 : size 4 = 3282226878408 ∧ total 4 = 12468057 := by
  refine ⟨calc4_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc4_1,calc4_2,calc4_3,calc4_4,calc4_5,calc4_6,calc4_7,calc4_8,calc4_9]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open Finset
open scoped Classical
section
private theorem data5_0r0 : subtotal 5 (capacity 5) 0 = 461836951482 := by decide +kernel
private theorem data5_0r1 : subtotal 5 (capacity 5) 1 = 410342905056 := by decide +kernel
private theorem data5_0r2 : subtotal 5 (capacity 5) 2 = 361226649894 := by decide +kernel
private theorem data5_0r3 : subtotal 5 (capacity 5) 3 = 314565406830 ∧ subtotal 5 (capacity 5) 4 = 270436396698 ∧ subtotal 5 (capacity 5) 5 = 228916840332 := by decide +kernel
private theorem data5_0r6 : subtotal 5 (capacity 5) 6 = 190930087650 ∧ subtotal 5 (capacity 5) 7 = 155722248084 ∧ subtotal 5 (capacity 5) 8 = 124231821336 ∧ subtotal 5 (capacity 5) 9 = 95690163360 := by decide +kernel
private theorem data5_0r10 : subtotal 5 (capacity 5) 10 = 71051355630 ∧ subtotal 5 (capacity 5) 11 = 49533789312 ∧ subtotal 5 (capacity 5) 12 = 32110694406 ∧ subtotal 5 (capacity 5) 13 = 0 ∧ subtotal 5 (capacity 5) 14 = 0 := by decide +kernel
private theorem data5_0r15 : subtotal 5 (capacity 5) 15 = 0 := by decide +kernel
private def data5_0 (d : ℕ) := ([461836951482,410342905056,361226649894,314565406830,270436396698,228916840332,190930087650,155722248084,124231821336,95690163360,71051355630,49533789312,32110694406,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_0 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (capacity 5) d = data5_0 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_0r0
  · exact data5_0r1
  · exact data5_0r2
  · exact data5_0r3.1
  · exact data5_0r3.2.1
  · exact data5_0r3.2.2
  · exact data5_0r6.1
  · exact data5_0r6.2.1
  · exact data5_0r6.2.2.1
  · exact data5_0r6.2.2.2
  · exact data5_0r10.1
  · exact data5_0r10.2.1
  · exact data5_0r10.2.2.1
  · exact data5_0r10.2.2.2.1
  · exact data5_0r10.2.2.2.2
  · exact data5_0r15
private theorem calc5_0 : size 5 = 2766595310070 := by
  rw [← col_rows 5]
  refine Eq.trans (table 5 (capacity 5) data5_0 test5_0) ?_
  decide +kernel
private theorem data5_1r0 : subtotal 5 (demand 5 77) 0 = 868390 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r1 : subtotal 5 (demand 5 77) 1 = 794972 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r2 : subtotal 5 (demand 5 77) 2 = 722550 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r3 : subtotal 5 (demand 5 77) 3 = 650810 ∧ subtotal 5 (demand 5 77) 4 = 579560 ∧ subtotal 5 (demand 5 77) 5 = 508742 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r6 : subtotal 5 (demand 5 77) 6 = 440634 ∧ subtotal 5 (demand 5 77) 7 = 373483 ∧ subtotal 5 (demand 5 77) 8 = 310011 ∧ subtotal 5 (demand 5 77) 9 = 248615 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r10 : subtotal 5 (demand 5 77) 10 = 192479 ∧ subtotal 5 (demand 5 77) 11 = 140132 ∧ subtotal 5 (demand 5 77) 12 = 95238 ∧ subtotal 5 (demand 5 77) 13 = 0 ∧ subtotal 5 (demand 5 77) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_1r15 : subtotal 5 (demand 5 77) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_1 (d : ℕ) := ([868390,794972,722550,650810,579560,508742,440634,373483,310011,248615,192479,140132,95238,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_1 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 77) d = data5_1 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_1r0
  · exact data5_1r1
  · exact data5_1r2
  · exact data5_1r3.1
  · exact data5_1r3.2.1
  · exact data5_1r3.2.2
  · exact data5_1r6.1
  · exact data5_1r6.2.1
  · exact data5_1r6.2.2.1
  · exact data5_1r6.2.2.2
  · exact data5_1r10.1
  · exact data5_1r10.2.1
  · exact data5_1r10.2.2.1
  · exact data5_1r10.2.2.2.1
  · exact data5_1r10.2.2.2.2
  · exact data5_1r15
private theorem calc5_1 : bill 5 77 = 5925616 := by
  rw [← fee_rows 5 77]
  refine Eq.trans (table 5 (demand 5 77) data5_1 test5_1) ?_
  decide +kernel
private theorem data5_2r0 : subtotal 5 (demand 5 102) 0 = 1753786 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r1 : subtotal 5 (demand 5 102) 1 = 1599444 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r2 : subtotal 5 (demand 5 102) 2 = 1445935 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r3 : subtotal 5 (demand 5 102) 3 = 1293595 ∧ subtotal 5 (demand 5 102) 4 = 1142880 ∧ subtotal 5 (demand 5 102) 5 = 994366 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r6 : subtotal 5 (demand 5 102) 6 = 852874 ∧ subtotal 5 (demand 5 102) 7 = 715428 ∧ subtotal 5 (demand 5 102) 8 = 587336 ∧ subtotal 5 (demand 5 102) 9 = 465665 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r10 : subtotal 5 (demand 5 102) 10 = 356229 ∧ subtotal 5 (demand 5 102) 11 = 256132 ∧ subtotal 5 (demand 5 102) 12 = 171738 ∧ subtotal 5 (demand 5 102) 13 = 0 ∧ subtotal 5 (demand 5 102) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_2r15 : subtotal 5 (demand 5 102) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_2 (d : ℕ) := ([1753786,1599444,1445935,1293595,1142880,994366,852874,715428,587336,465665,356229,256132,171738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_2 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 102) d = data5_2 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_2r0
  · exact data5_2r1
  · exact data5_2r2
  · exact data5_2r3.1
  · exact data5_2r3.2.1
  · exact data5_2r3.2.2
  · exact data5_2r6.1
  · exact data5_2r6.2.1
  · exact data5_2r6.2.2.1
  · exact data5_2r6.2.2.2
  · exact data5_2r10.1
  · exact data5_2r10.2.1
  · exact data5_2r10.2.2.1
  · exact data5_2r10.2.2.2.1
  · exact data5_2r10.2.2.2.2
  · exact data5_2r15
private theorem calc5_2 : bill 5 102 = 11635408 := by
  rw [← fee_rows 5 102]
  refine Eq.trans (table 5 (demand 5 102) data5_2 test5_2) ?_
  decide +kernel
private theorem data5_3r0 : subtotal 5 (demand 5 98) 0 = 1588978 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r1 : subtotal 5 (demand 5 98) 1 = 1450195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r2 : subtotal 5 (demand 5 98) 2 = 1312145 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r3 : subtotal 5 (demand 5 98) 3 = 1175060 ∧ subtotal 5 (demand 5 98) 4 = 1039292 ∧ subtotal 5 (demand 5 98) 5 = 905313 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r6 : subtotal 5 (demand 5 98) 6 = 777490 ∧ subtotal 5 (demand 5 98) 7 = 653077 ∧ subtotal 5 (demand 5 98) 8 = 536916 ∧ subtotal 5 (demand 5 98) 9 = 426317 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r10 : subtotal 5 (demand 5 98) 10 = 326627 ∧ subtotal 5 (demand 5 98) 11 = 235220 ∧ subtotal 5 (demand 5 98) 12 = 157986 ∧ subtotal 5 (demand 5 98) 13 = 0 ∧ subtotal 5 (demand 5 98) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_3r15 : subtotal 5 (demand 5 98) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_3 (d : ℕ) := ([1588978,1450195,1312145,1175060,1039292,905313,777490,653077,536916,426317,326627,235220,157986,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_3 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 98) d = data5_3 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_3r0
  · exact data5_3r1
  · exact data5_3r2
  · exact data5_3r3.1
  · exact data5_3r3.2.1
  · exact data5_3r3.2.2
  · exact data5_3r6.1
  · exact data5_3r6.2.1
  · exact data5_3r6.2.2.1
  · exact data5_3r6.2.2.2
  · exact data5_3r10.1
  · exact data5_3r10.2.1
  · exact data5_3r10.2.2.1
  · exact data5_3r10.2.2.2.1
  · exact data5_3r10.2.2.2.2
  · exact data5_3r15
private theorem calc5_3 : bill 5 98 = 10584616 := by
  rw [← fee_rows 5 98]
  refine Eq.trans (table 5 (demand 5 98) data5_3 test5_3) ?_
  decide +kernel
private theorem data5_4r0 : subtotal 5 (demand 5 97) 0 = 1549140 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r1 : subtotal 5 (demand 5 97) 1 = 1414092 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r2 : subtotal 5 (demand 5 97) 2 = 1279760 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r3 : subtotal 5 (demand 5 97) 3 = 1146350 ∧ subtotal 5 (demand 5 97) 4 = 1014188 ∧ subtotal 5 (demand 5 97) 5 = 883720 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r6 : subtotal 5 (demand 5 97) 6 = 759202 ∧ subtotal 5 (demand 5 97) 7 = 637943 ∧ subtotal 5 (demand 5 97) 8 = 524671 ∧ subtotal 5 (demand 5 97) 9 = 416755 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r10 : subtotal 5 (demand 5 97) 10 = 319429 ∧ subtotal 5 (demand 5 97) 11 = 230132 ∧ subtotal 5 (demand 5 97) 12 = 154638 ∧ subtotal 5 (demand 5 97) 13 = 0 ∧ subtotal 5 (demand 5 97) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_4r15 : subtotal 5 (demand 5 97) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_4 (d : ℕ) := ([1549140,1414092,1279760,1146350,1014188,883720,759202,637943,524671,416755,319429,230132,154638,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_4 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 97) d = data5_4 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_4r0
  · exact data5_4r1
  · exact data5_4r2
  · exact data5_4r3.1
  · exact data5_4r3.2.1
  · exact data5_4r3.2.2
  · exact data5_4r6.1
  · exact data5_4r6.2.1
  · exact data5_4r6.2.2.1
  · exact data5_4r6.2.2.2
  · exact data5_4r10.1
  · exact data5_4r10.2.1
  · exact data5_4r10.2.2.1
  · exact data5_4r10.2.2.2.1
  · exact data5_4r10.2.2.2.2
  · exact data5_4r15
private theorem calc5_4 : bill 5 97 = 10330020 := by
  rw [← fee_rows 5 97]
  refine Eq.trans (table 5 (demand 5 97) data5_4 test5_4) ?_
  decide +kernel
private theorem data5_5r0 : subtotal 5 (demand 5 93) 0 = 1395186 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r1 : subtotal 5 (demand 5 93) 1 = 1274480 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r2 : subtotal 5 (demand 5 93) 2 = 1154450 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r3 : subtotal 5 (demand 5 93) 3 = 1035198 ∧ subtotal 5 (demand 5 93) 4 = 916946 ∧ subtotal 5 (demand 5 93) 5 = 800036 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r6 : subtotal 5 (demand 5 93) 6 = 688290 ∧ subtotal 5 (demand 5 93) 7 = 579227 ∧ subtotal 5 (demand 5 93) 8 = 477131 ∧ subtotal 5 (demand 5 93) 9 = 379607 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r10 : subtotal 5 (demand 5 93) 10 = 291447 ∧ subtotal 5 (demand 5 93) 11 = 210340 ∧ subtotal 5 (demand 5 93) 12 = 141606 ∧ subtotal 5 (demand 5 93) 13 = 0 ∧ subtotal 5 (demand 5 93) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_5r15 : subtotal 5 (demand 5 93) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_5 (d : ℕ) := ([1395186,1274480,1154450,1035198,916946,800036,688290,579227,477131,379607,291447,210340,141606,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_5 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 93) d = data5_5 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_5r0
  · exact data5_5r1
  · exact data5_5r2
  · exact data5_5r3.1
  · exact data5_5r3.2.1
  · exact data5_5r3.2.2
  · exact data5_5r6.1
  · exact data5_5r6.2.1
  · exact data5_5r6.2.2.1
  · exact data5_5r6.2.2.2
  · exact data5_5r10.1
  · exact data5_5r10.2.1
  · exact data5_5r10.2.2.1
  · exact data5_5r10.2.2.2.1
  · exact data5_5r10.2.2.2.2
  · exact data5_5r15
private theorem calc5_5 : bill 5 93 = 9343944 := by
  rw [← fee_rows 5 93]
  refine Eq.trans (table 5 (demand 5 93) data5_5 test5_5) ?_
  decide +kernel
private theorem data5_6r0 : subtotal 5 (demand 5 92) 0 = 1358061 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r1 : subtotal 5 (demand 5 92) 1 = 1240789 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r2 : subtotal 5 (demand 5 92) 2 = 1124190 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r3 : subtotal 5 (demand 5 92) 3 = 1008340 ∧ subtotal 5 (demand 5 92) 4 = 893435 ∧ subtotal 5 (demand 5 92) 5 = 779791 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r6 : subtotal 5 (demand 5 92) 6 = 671124 ∧ subtotal 5 (demand 5 92) 7 = 565003 ∧ subtotal 5 (demand 5 92) 8 = 465606 ∧ subtotal 5 (demand 5 92) 9 = 370595 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r10 : subtotal 5 (demand 5 92) 10 = 284654 ∧ subtotal 5 (demand 5 92) 11 = 205532 ∧ subtotal 5 (demand 5 92) 12 = 138438 ∧ subtotal 5 (demand 5 92) 13 = 0 ∧ subtotal 5 (demand 5 92) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_6r15 : subtotal 5 (demand 5 92) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_6 (d : ℕ) := ([1358061,1240789,1124190,1008340,893435,779791,671124,565003,465606,370595,284654,205532,138438,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_6 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 92) d = data5_6 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_6r0
  · exact data5_6r1
  · exact data5_6r2
  · exact data5_6r3.1
  · exact data5_6r3.2.1
  · exact data5_6r3.2.2
  · exact data5_6r6.1
  · exact data5_6r6.2.1
  · exact data5_6r6.2.2.1
  · exact data5_6r6.2.2.2
  · exact data5_6r10.1
  · exact data5_6r10.2.1
  · exact data5_6r10.2.2.1
  · exact data5_6r10.2.2.2.1
  · exact data5_6r10.2.2.2.2
  · exact data5_6r15
private theorem calc5_6 : bill 5 92 = 9105558 := by
  rw [← fee_rows 5 92]
  refine Eq.trans (table 5 (demand 5 92) data5_6 test5_6) ?_
  decide +kernel
private theorem data5_7r0 : subtotal 5 (demand 5 88) 0 = 1215143 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r1 : subtotal 5 (demand 5 88) 1 = 1110970 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r2 : subtotal 5 (demand 5 88) 2 = 1007490 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r3 : subtotal 5 (demand 5 88) 3 = 904675 ∧ subtotal 5 (demand 5 88) 4 = 802617 ∧ subtotal 5 (demand 5 88) 5 = 701528 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r6 : subtotal 5 (demand 5 88) 6 = 604710 ∧ subtotal 5 (demand 5 88) 7 = 509927 ∧ subtotal 5 (demand 5 88) 8 = 420946 ∧ subtotal 5 (demand 5 88) 9 = 335647 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r10 : subtotal 5 (demand 5 88) 10 = 258292 ∧ subtotal 5 (demand 5 88) 11 = 186860 ∧ subtotal 5 (demand 5 88) 12 = 126126 ∧ subtotal 5 (demand 5 88) 13 = 0 ∧ subtotal 5 (demand 5 88) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_7r15 : subtotal 5 (demand 5 88) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_7 (d : ℕ) := ([1215143,1110970,1007490,904675,802617,701528,604710,509927,420946,335647,258292,186860,126126,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_7 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 88) d = data5_7 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_7r0
  · exact data5_7r1
  · exact data5_7r2
  · exact data5_7r3.1
  · exact data5_7r3.2.1
  · exact data5_7r3.2.2
  · exact data5_7r6.1
  · exact data5_7r6.2.1
  · exact data5_7r6.2.2.1
  · exact data5_7r6.2.2.2
  · exact data5_7r10.1
  · exact data5_7r10.2.1
  · exact data5_7r10.2.2.1
  · exact data5_7r10.2.2.2.1
  · exact data5_7r10.2.2.2.2
  · exact data5_7r15
private theorem calc5_7 : bill 5 88 = 8184931 := by
  rw [← fee_rows 5 88]
  refine Eq.trans (table 5 (demand 5 88) data5_7 test5_7) ?_
  decide +kernel
private theorem data5_8r0 : subtotal 5 (demand 5 87) 0 = 1180812 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r1 : subtotal 5 (demand 5 87) 1 = 1079754 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r2 : subtotal 5 (demand 5 87) 2 = 979402 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r3 : subtotal 5 (demand 5 87) 3 = 879702 ∧ subtotal 5 (demand 5 87) 4 = 780720 ∧ subtotal 5 (demand 5 87) 5 = 682642 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r6 : subtotal 5 (demand 5 87) 6 = 588669 ∧ subtotal 5 (demand 5 87) 7 = 496613 ∧ subtotal 5 (demand 5 87) 8 = 410141 ∧ subtotal 5 (demand 5 87) 9 = 327185 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r10 : subtotal 5 (demand 5 87) 10 = 251904 ∧ subtotal 5 (demand 5 87) 11 = 182332 ∧ subtotal 5 (demand 5 87) 12 = 123138 ∧ subtotal 5 (demand 5 87) 13 = 0 ∧ subtotal 5 (demand 5 87) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_8r15 : subtotal 5 (demand 5 87) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_8 (d : ℕ) := ([1180812,1079754,979402,879702,780720,682642,588669,496613,410141,327185,251904,182332,123138,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_8 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 87) d = data5_8 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_8r0
  · exact data5_8r1
  · exact data5_8r2
  · exact data5_8r3.1
  · exact data5_8r3.2.1
  · exact data5_8r3.2.2
  · exact data5_8r6.1
  · exact data5_8r6.2.1
  · exact data5_8r6.2.2.1
  · exact data5_8r6.2.2.2
  · exact data5_8r10.1
  · exact data5_8r10.2.1
  · exact data5_8r10.2.2.1
  · exact data5_8r10.2.2.2.1
  · exact data5_8r10.2.2.2.2
  · exact data5_8r15
private theorem calc5_8 : bill 5 87 = 7963014 := by
  rw [← fee_rows 5 87]
  refine Eq.trans (table 5 (demand 5 87) data5_8 test5_8) ?_
  decide +kernel
private theorem data5_9r0 : subtotal 5 (demand 5 83) 0 = 1049068 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r1 : subtotal 5 (demand 5 83) 1 = 959842 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r2 : subtotal 5 (demand 5 83) 2 = 871402 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r3 : subtotal 5 (demand 5 83) 3 = 783590 ∧ subtotal 5 (demand 5 83) 4 = 696368 ∧ subtotal 5 (demand 5 83) 5 = 609818 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r6 : subtotal 5 (demand 5 83) 6 = 526755 ∧ subtotal 5 (demand 5 83) 7 = 445177 ∧ subtotal 5 (demand 5 83) 8 = 368361 ∧ subtotal 5 (demand 5 83) 9 = 294437 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r10 : subtotal 5 (demand 5 83) 10 = 227162 ∧ subtotal 5 (demand 5 83) 11 = 164780 ∧ subtotal 5 (demand 5 83) 12 = 111546 ∧ subtotal 5 (demand 5 83) 13 = 0 ∧ subtotal 5 (demand 5 83) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_9r15 : subtotal 5 (demand 5 83) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_9 (d : ℕ) := ([1049068,959842,871402,783590,696368,609818,526755,445177,368361,294437,227162,164780,111546,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_9 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 83) d = data5_9 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_9r0
  · exact data5_9r1
  · exact data5_9r2
  · exact data5_9r3.1
  · exact data5_9r3.2.1
  · exact data5_9r3.2.2
  · exact data5_9r6.1
  · exact data5_9r6.2.1
  · exact data5_9r6.2.2.1
  · exact data5_9r6.2.2.2
  · exact data5_9r10.1
  · exact data5_9r10.2.1
  · exact data5_9r10.2.2.1
  · exact data5_9r10.2.2.2.1
  · exact data5_9r10.2.2.2.2
  · exact data5_9r15
private theorem calc5_9 : bill 5 83 = 7108306 := by
  rw [← fee_rows 5 83]
  refine Eq.trans (table 5 (demand 5 83) data5_9 test5_9) ?_
  decide +kernel
private theorem data5_10r0 : subtotal 5 (demand 5 82) 0 = 1017536 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r1 : subtotal 5 (demand 5 82) 1 = 931109 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r2 : subtotal 5 (demand 5 82) 2 = 845495 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r3 : subtotal 5 (demand 5 82) 3 = 760510 ∧ subtotal 5 (demand 5 82) 4 = 676090 ∧ subtotal 5 (demand 5 82) 5 = 592292 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r6 : subtotal 5 (demand 5 82) 6 = 511839 ∧ subtotal 5 (demand 5 82) 7 = 432773 ∧ subtotal 5 (demand 5 82) 8 = 358276 ∧ subtotal 5 (demand 5 82) 9 = 286525 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r10 : subtotal 5 (demand 5 82) 10 = 221179 ∧ subtotal 5 (demand 5 82) 11 = 160532 ∧ subtotal 5 (demand 5 82) 12 = 108738 ∧ subtotal 5 (demand 5 82) 13 = 0 ∧ subtotal 5 (demand 5 82) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_10r15 : subtotal 5 (demand 5 82) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_10 (d : ℕ) := ([1017536,931109,845495,760510,676090,592292,511839,432773,358276,286525,221179,160532,108738,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_10 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 82) d = data5_10 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_10r0
  · exact data5_10r1
  · exact data5_10r2
  · exact data5_10r3.1
  · exact data5_10r3.2.1
  · exact data5_10r3.2.2
  · exact data5_10r6.1
  · exact data5_10r6.2.1
  · exact data5_10r6.2.2.1
  · exact data5_10r6.2.2.2
  · exact data5_10r10.1
  · exact data5_10r10.2.1
  · exact data5_10r10.2.2.1
  · exact data5_10r10.2.2.2.1
  · exact data5_10r10.2.2.2.2
  · exact data5_10r15
private theorem calc5_10 : bill 5 82 = 6902894 := by
  rw [← fee_rows 5 82]
  refine Eq.trans (table 5 (demand 5 82) data5_10 test5_10) ?_
  decide +kernel
private theorem data5_11r0 : subtotal 5 (demand 5 78) 0 = 897083 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r1 : subtotal 5 (demand 5 78) 1 = 821195 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r2 : subtotal 5 (demand 5 78) 2 = 746260 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r3 : subtotal 5 (demand 5 78) 3 = 671990 ∧ subtotal 5 (demand 5 78) 4 = 598218 ∧ subtotal 5 (demand 5 78) 5 = 524908 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r6 : subtotal 5 (demand 5 78) 6 = 454425 ∧ subtotal 5 (demand 5 78) 7 = 384977 ∧ subtotal 5 (demand 5 78) 8 = 319376 ∧ subtotal 5 (demand 5 78) 9 = 255977 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r10 : subtotal 5 (demand 5 78) 10 = 198057 ∧ subtotal 5 (demand 5 78) 11 = 144100 ∧ subtotal 5 (demand 5 78) 12 = 97866 ∧ subtotal 5 (demand 5 78) 13 = 0 ∧ subtotal 5 (demand 5 78) 14 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private theorem data5_11r15 : subtotal 5 (demand 5 78) 15 = 0 := by simp only [←Fast.cost_eq] <;> decide +kernel
private def data5_11 (d : ℕ) := ([897083,821195,746260,671990,598218,524908,454425,384977,319376,255977,198057,144100,97866,0,0,0] : List ℕ)[d]?.getD 0
private theorem test5_11 (d : ℕ) (hd : d<wt 5/3+1) : subtotal 5 (demand 5 78) d = data5_11 d := by
  change d < 16 at hd
  interval_cases d
  · exact data5_11r0
  · exact data5_11r1
  · exact data5_11r2
  · exact data5_11r3.1
  · exact data5_11r3.2.1
  · exact data5_11r3.2.2
  · exact data5_11r6.1
  · exact data5_11r6.2.1
  · exact data5_11r6.2.2.1
  · exact data5_11r6.2.2.2
  · exact data5_11r10.1
  · exact data5_11r10.2.1
  · exact data5_11r10.2.2.1
  · exact data5_11r10.2.2.2.1
  · exact data5_11r10.2.2.2.2
  · exact data5_11r15
private theorem calc5_11 : bill 5 78 = 6114432 := by
  rw [← fee_rows 5 78]
  refine Eq.trans (table 5 (demand 5 78) data5_11 test5_11) ?_
  decide +kernel
theorem layer5 : size 5 = 2766595310070 ∧ total 5 = 10526281 := by
  refine ⟨calc5_0,?_⟩
  simp only [total,sum_range_succ,sum_range_zero,Nat.reduceMul,Nat.reduceSub,calc5_1,calc5_2,calc5_3,calc5_4,calc5_5,calc5_6,calc5_7,calc5_8,calc5_9,calc5_10,calc5_11]
  <;> decide +kernel
end
end Pine71.Contact.JointSeed.Quintic
end
end
