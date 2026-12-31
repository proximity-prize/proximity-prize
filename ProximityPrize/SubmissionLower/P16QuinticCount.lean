import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P16JointBridge

set_option linter.all false
set_option Elab.async false

section UnitQuinticCount
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
def ceiling (i : ℕ) := 102*178305-i*132102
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
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
