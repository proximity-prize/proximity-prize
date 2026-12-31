import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelSpan
import ProximityPrize.SubmissionLower.P16HingeStack
import ProximityPrize.SubmissionLower.P16Slateord6_19
import ProximityPrize.SubmissionLower.P16BevelQuartic

section PackP16TiltCost7113
set_option linter.all false
set_option Elab.async false

section UnitTiltCost7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-!
# Physical dimension and slope discount for the fourth cap

Use g = b+c+d to group physical monomials. The three large volume
computations then require one sum of 63,001 explicitly priced rows each.
On the slope board the fourth cap preserves the effective price, so the
same line discount applies to the flat four-cap cost.
-/


noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ R₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



def tiles (a w l q₀ R₀ L : ℕ) := (Hinge.pool a w l q₀).filter fun x => x 2+2*x 3 ≤ R₀ ∧ Finsupp.weight slope x ≤ L

theorem tile : x ∈ tiles n w l q₀ R₀ L ↔ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧
    x 2+x 3 ≤ q₀ ∧ x 2+2*x 3 ≤ R₀ ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Hinge.inside,slope_eq]
  tauto

def charge (w l q₀ R₀ L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  Tickets.Fourth.fee w l q₀ R₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w l q₀ R₀ L m : ℕ) := ∑ x ∈ tiles n w l q₀ R₀ L,charge w l q₀ R₀ L m x
def keys (n w l q₀ R₀ L m : ℕ) := (tiles n w l q₀ R₀ L).sigma (fun x => range (charge w l q₀ R₀ L m x))
theorem keys_card (m : ℕ) : (keys n w l q₀ R₀ L m).card = bill n w l q₀ R₀ L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w l q₀ R₀ L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w l q₀ R₀ L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w l q₀ R₀ L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w l q₀ R₀ L m) ≤ bill n w l q₀ R₀ L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w l q₀ R₀ L) (hi : i < charge w l q₀ R₀ L m x) (α : k) :
    col α m x i ∈ targets α n w l q₀ R₀ L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ R₀ L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w l q₀ R₀ L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w l q₀ R₀ L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ q₀ → c+2*d ≤ R₀ →
      h < Tickets.Fourth.fee w l q₀ R₀ (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hr hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w l q₀ R₀ L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hd,hc,hr,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Fourth.fee w l q₀ R₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Fourth.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc hr
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w l q₀ R₀ L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ R₀ L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc hr htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ R₀ L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc hr
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w l q₀ R₀ L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w l q₀ R₀ L m := by
  obtain ⟨ha,hw,hl,hc,hr,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc hr htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring



/-- Pay the fourth cap and the slope on the same monomial. -/
def volume (a w z q₀ R₀ L d n : ℕ) :=
  ∑ x ∈ tiles a w z q₀ R₀ L, (n-d*x.degree)

end Pine71.Bevel.Tilt
end
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L g i j k n d : ℕ}

def last0 (a L g : ℕ) := min (a-g) (L-2*g)
def last3 (z h s : ℕ) := min z (min h (s/2))
def last2 (h s j : ℕ) := min (h-j) (s-2*j)
abbrev Indices := Σ _g : ℕ,Σ _j : ℕ,Σ _i : ℕ,ℕ
def indexBox (a w z p R L : ℕ) : Finset Indices :=
  (range (w+1)).sigma fun g =>
    (range (last3 z (min g p) (min R (w-g))+1)).sigma fun j =>
      (range (last2 (min g p) (min R (w-g)) j+1)).sigma fun _i => range (last0 a L g+1)
def pointOf (x : Indices) := vec x.2.2.2 (x.1-x.2.2.1-x.2.1) x.2.2.1 x.2.1
def indexOf (x : Shape) : Indices := ⟨x 1+x 2+x 3,x 3,x 2,x 0⟩

theorem volume_box (ha : w ≤ a) (hl : 2*w ≤ L) :
    volume a w z p R L d n =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),(n-d*(k+g)) := by
  have e : volume a w z p R L d n =
      ∑ x ∈ indexBox a w z p R L,(n-d*(x.2.2.2+x.1)) := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [tile,ord_eq,deg_eq]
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
    rw [deg_eq]
    change n-d*(x 0+x 1+x 2+x 3) = n-d*(x 0+(x 1+x 2+x 3))
    simp only [add_assoc]
  rw [e]
  simp only [indexBox,sum_sigma]

def multiplicity (z h s : ℕ) :=
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  (2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1))/2

theorem coefficient (z h s : ℕ) :
    ∑ j ∈ range (last3 z h s+1),(last2 h s j+1) = multiplicity z h s := by
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := last2 h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have piece (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v last2 r l last3 at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl piece
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p
  have q := sum_range_id_mul_two r
  have bal : 2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) = 2*l*(l+1)+2*m := by
    have y := Nat.sub_add_cancel hr
    have w := congrArg (fun x => (s+1)*x) y
    unfold m
    zify at e p q w ⊢
    linear_combination -2*e + 2*p - q + 2*w
  change m = (2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1))/2
  rw [bal, Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R L g i j k n d e : ℕ}

def weight (n d g e : ℕ) := (e+1)*(n-d*g) - d*((e+1)*e/2)
theorem triangle (he : d*(e+g) ≤ n) :
    ∑ k ∈ range (e+1),(n-d*(k+g)) = weight n d g e := by
  have eq : (∑ k ∈ range (e+1),(n-d*(k+g))) + d*(∑ k ∈ range (e+1),k) =
      ∑ _k ∈ range (e+1),(n-d*g) := by
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_right
      (Nat.le_of_lt_succ (mem_range.mp hk)) g)) he
    rw [mul_add] at h ⊢
    omega
  have t := sum_range_id_mul_two (e+1)
  rw [Nat.add_sub_cancel] at t
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at eq
  rw [weight,←t,Nat.mul_div_cancel _ (by decide),←eq,Nat.add_sub_cancel]

def massAt (a w z p R L d n g : ℕ) :=
  multiplicity z (min g p) (min R (w-g)) * weight n d g (last0 a L g)

theorem mass (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ n) :
    volume a w z p R L d n = ∑ g ∈ range (w+1), massAt a w z p R L d n g := by
  rw [volume_box ha hl]
  refine sum_congr rfl fun g hg => ?_
  have hw := mem_range.mp hg
  have ok : d*(last0 a L g+g) ≤ n :=
    (Nat.mul_le_mul_left d (show last0 a L g+g ≤ a by unfold last0; omega)).trans hn
  simp only [triangle ok,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_mul,coefficient]
  rfl
end Pine71.Bevel.Tilt
end

end UnitTiltCost7113
end PackP16TiltCost7113
