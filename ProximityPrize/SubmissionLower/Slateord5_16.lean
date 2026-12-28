import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.Slateord5_15
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.ScalarSection
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.BendRows
import ProximityPrize.SubmissionLower.BevelMeter
set_option linter.all false
set_option Elab.async false

section AgMerge_DoubleRowThree
set_option autoImplicit false

section DoubleRowThree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open Biv
def markAt (r c d : ℕ) := 2*c+(if r=2 then 2 else 3)*d
def plate (w z p r t : ℕ) := (sheets w).filter fun x =>
  x.2.2.1≤z ∧ x.2.1+x.2.2.1≤p ∧ markAt r x.2.1 x.2.2.1=t

theorem plate_mem : (b,c,d,s) ∈ plate w z p r t ↔
    b+2*c+3*d+s=w ∧ d≤z ∧ c+d≤p ∧ markAt r c d=t := by
  rw [plate,mem_filter,sheet_mem]

def weight (a w z p r t : ℕ) := ∑ x ∈ plate w z p r t, (a+1-prefixDegree x)

theorem row_eq (a w z p r q t : ℕ) :
    (rowC a w z p r q t).card = if q≤t then weight a w z p r (t-q) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t then 1 else 0
    have he : (rowC a w z p r q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      have he : rowC a w z p r q t=(Contact.entries a w w).filter
          (fun x => x 3≤z ∧ x 2+x 3≤p ∧ mark r x+q=t) := by
        ext x
        simp only [rowC,mem_filter,Hinge.inside,entry,ord_eq]
        omega
      rw [he];simp [f]
    rw [he,weight,plate,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    have hw (i : ℕ) : mark r (vec i b c d)=markAt r c d := by rw [mark_eq];rfl
    simp only [f,hw]
    change (∑ _ ∈ range (a+1-(b+c+d)),if d≤z ∧ c+d≤p ∧ markAt r c d+q=t then 1 else 0) =
      if d≤z ∧ c+d≤p ∧ markAt r c d=t-q then a+1-(b+c+d) else 0
    simp [show (markAt r c d+q=t)=(markAt r c d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {k : ℕ} {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m,(k+1+2*i)=m*(k+m) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
    mul_comm 2 (∑ i ∈ range m,i),sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one];ring


def start (p t : ℕ) := max (t%2) (t-2*p)
def length (z p t : ℕ) := (min z (t/3)+2-start p t)/2
def last3 (p t i : ℕ) := start p t+2*i
def prev3 (p t i : ℕ) := (t-3*last3 p t i)/2
def plot3 (w p t : ℕ) (x : ℕ×ℕ) : Cell :=
  (x.2,prev3 p t x.1,last3 p t x.1,w-t-x.2)

theorem start_parity (p t : ℕ) : (start p t)%2=t%2 := by
  unfold start;omega

theorem three_data (hi : i<length z p t) :
    last3 p t i ≤ z ∧ prev3 p t i+last3 p t i≤p ∧ 2*prev3 p t i+3*last3 p t i=t := by
  unfold length at hi
  have hh : t≤start p t+2*p := by unfold start;omega
  have := start_parity p t
  unfold prev3 last3
  omega

theorem three_back (hd : d≤z) (hp : c+d≤p) (ht : 2*c+3*d=t) :
    (d-start p t)/2 < length z p t ∧ last3 p t ((d-start p t)/2)=d ∧
    prev3 p t ((d-start p t)/2)=c := by
  have hs : start p t≤d := by unfold start;omega
  have := start_parity p t
  unfold length prev3 last3
  omega

theorem three_sum (a w z p t : ℕ) :
    weight a w z p 3 t =
      ∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t), (a+1-(j+prev3 p t i+last3 p t i)) := by
  symm
  rw [←sum_product',weight]
  refine sum_bij' (fun x _ => plot3 w p t x) (fun y _ => ((y.2.2.1-start p t)/2,y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    rw [plot3,plate_mem]
    have he := three_data hij.1
    exact ⟨by simp only;omega,he⟩
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    exact mem_product.mpr ⟨mem_range.mpr (three_back hz hp ht).1,mem_range.mpr (by omega)⟩
  · rintro ⟨i,j⟩ _
    simp only [plot3,last3,Prod.mk.injEq,and_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    obtain ⟨he,hz,hp,ht⟩ := h
    change 2*c+3*d=t at ht
    obtain ⟨_,hh,hg⟩ := three_back hz hp ht
    simp only [plot3,hh,hg,Prod.mk.injEq,true_and];omega

def vol3 (a w z p t : ℕ) :=
  (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2

theorem three_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 3 t = vol3 a w z p t := by
  rw [three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+start p t-w+1+2*i) := by
    intro i hi
    refine descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,ascending,
      mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
  rw [vol3,←he,Nat.mul_div_cancel_left _ (by decide)]

end Aster71.DoubleCut
end
end
end DoubleRowThree

section DoubleRowTwo
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

open Biv
def choices (w z t : ℕ) := min (w-t) (min z (t/2))+1
def plot2 (w t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t/2-x.1,x.1,w-t-x.1-x.2)

theorem two_sum (ht : t≤w) (he : t%2=0) (hp : t≤2*p) (a z : ℕ) :
    weight a w z p 2 t =
      ∑ i ∈ range (choices w z t),∑ j ∈ range (w-t-i+1), (a+1-(j+t/2)) := by
  symm
  rw [sum_sigma',weight]
  refine sum_bij' (fun x _ => plot2 w t x) (fun y _ => ⟨y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    rw [plot2,plate_mem]
    simp only [markAt,ite_true];omega
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [mem_sigma,mem_range,choices];omega
  · rintro ⟨i,j⟩ _
    rfl
  · rintro ⟨b,c,d,s⟩ h
    rw [plate_mem] at h
    simp only [markAt,ite_true] at h
    simp only [plot2,Prod.mk.injEq,true_and];omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,choices] at hij
    change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
    omega

def integrated (m t n : ℤ) :=
  n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)

def vol2 (a w z p t : ℕ) :=
  if t≤w ∧ t%2=0 ∧ t≤2*p then
    (integrated (w-t:ℕ) (a-t/2:ℕ) (choices w z t)/6).toNat
  else 0

theorem fiber2 (ha : w≤a) (ht : t≤w) (he : t%2=0) (hi : i≤w-t) :
    2*∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) =
      (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)) := by
  refine descending fun j hj => ?_
  omega

theorem families (ha : w≤a) (ht : t≤w) (he : t%2=0) (hn : n≤w-t+1) :
    6*((∑ i ∈ range n,∑ j ∈ range (w-t-i+1),(a+1-(j+t/2)) : ℕ):ℤ) =
      integrated (w-t:ℕ) (a-t/2:ℕ) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hg : (2:ℤ)*((∑ j ∈ range (w-t-n+1),(a+1-(j+t/2)) : ℕ):ℤ) =
        ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ) := by
      have h := congrArg (fun y : ℕ => (y:ℤ)) (fiber2 ha ht he (i:=n) (by omega))
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Nat.cast_sub (by omega : w-t-n≤2*(a-t/2)+2),
        Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
      exact h
    rw [Nat.cast_sub (show n≤w-t by omega)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 3*hg

theorem two_closed (ha : w≤a) (z p t : ℕ) :
    weight a w z p 2 t = vol2 a w z p t := by
  unfold vol2
  split
  · rename_i h
    obtain ⟨ht,he,hp⟩ := h
    rw [two_sum ht he hp,←families ha ht he (n:=choices w z t) (by unfold choices;omega)]
    omega
  · rename_i h
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨b,c,d,s⟩ := x
    rw [plate_mem] at hx
    simp only [markAt,ite_true] at hx
    omega

def volume (a w z p r q t : ℕ) :=
  if q≤t then if r=2 then vol2 a w z p (t-q) else vol3 a w z p (t-q) else 0

theorem volume_eq (ha : w≤a) (hr : r=2 ∨ r=3) (z p q t : ℕ) :
    (rowC a w z p r q t).card = volume a w z p r q t := by
  rw [row_eq,volume]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,two_closed ha]
  · rw [if_neg (by decide : ¬ (3:ℕ)=2),three_closed ha]

end Aster71.DoubleCut
end
end
end DoubleRowTwo
end AgMerge_DoubleRowThree

section AgMerge_FacetCurve
set_option autoImplicit false

section FacetCurve
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  ((m:ℚ)+n)/(r*r)+n/r+(20*969*t/((38*y+78*969*x)*z)+(969/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hT : blend θ (38*y+78*969*x) (38*y'+78*969*x') =
      38*blend θ y y'+78*969*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<38*y+78*969*x by positivity)
    (show 0<38*y'+78*969*x' by positivity) hz hz' (show (0:ℚ)≤20*969*t by positivity)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(969/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 969*i<j)
    (h : cutTest c (969*(m+n)) n (39*969*t*j) j (j-969*i) ((38*j+40*969*i)*e) j=true) :
    Turn c m n t i (j-969*i) e (j/969) := by
  have hs := cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
    (show 0<(38*j+40*969*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (969:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  rw [show ((969:ℚ)*(m+n))/(j*(j/969))=((m:ℚ)+n)/((j/969)*(j/969)) by ring] at hs
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  rw [show (38:ℚ)*(j-969*i)+78*969*i=38*j+40*969*i by ring]
  field_simp
  <;> ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 969*k<y
  cap : y≤969*l
  gain : Cut (cash b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (39*969*both b u a w l*47282) y (y-969*k) (38*y+40*969*k) (y/969)
  bend : Turn (cash b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-969*k) e (y/969)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/969) (y'/969)=blend θ y y'/969 := by unfold blend;ring
  have hD : blend θ (y-969*x) (y'-969*x') = blend θ y y'-969*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (38*y+40*969*x) (38*y'+40*969*x')=
        38*blend θ y y'+40*969*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<38*y+40*969*x by positivity) (show 0<38*y'+40*969*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 969*k<y ∧ y≤969*l) &&
    cutTest (cash b u) (969*(m+n)) n (39*969*m*47282) y (y-969*k) (38*y+40*969*k) y &&
    cutTest (cash b u) (969*(m+n)) n (39*969*(m*hazard u)*y) y (y-969*k) ((38*y+40*969*k)*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*969*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 969*k<y) (he : 0<e)
    (hc : Cut c (969*(m+n)) n (39*969*m*47282) y (y-969*k) (38*y+40*969*k) (y/969))
    (hd : Turn c m n (m*t) (k:ℚ) (y-969*k) e (y/969)) :
    SlashF c m n k (969/max 47282 ((t:ℚ)*y/e)) (y/969) := by
  unfold Cut at hc
  have hpay : (((969*(m+n):ℕ):ℚ))/(y*(y/969))=((m:ℚ)+n)/((y/969)*(y/969)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/969-k=(y-969*k)/969 := by ring
  have hsmall : (969:ℚ)/max 47282 ((t:ℚ)*y/e) ≤ 1/48 := by
    have hm : (47282:ℚ) ≤ max 47282 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-969*k)+78*969*k=38*y+40*969*k by ring] at hd
  rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47282≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 969=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47282 ((hazard u:ℚ)*y/e)
  have hk : 47282≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,969/κ,y/969,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ
    (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell
end
end FacetCurve

section FacetChain
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def chainF (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && nodeTestF b u a w l e j y &&
      chainF b u a w l e j y xs

theorem march_soundF (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainF b u a w l e i x xs=true) (ho : OfferF b u a w l e i x) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<(march k i x xs:ℚ)+1 ∧ OfferF b u a w l e s z := by
  induction xs generalizing i x with
  | nil =>
    rw [chainF,decide_eq_true_eq] at h
    exact ⟨i,x,hk.trans h,by rw [march];linarith,ho⟩
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainF,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    · rename_i hkj
      exact OfferF.segment he hi hx hkj ho (node_soundF he hj)
    · exact ih hh (node_soundF he hj)

theorem bdr_soundF (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainF b u a w l e i x xs=true) (ho : nodeTestF b u a w l e i x=true) :
    SuitableF b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_soundF he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (node_soundF he ho)
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  refine ⟨s,z,?_,hz,hh⟩
  rw [Nat.mul_comm (6*radius u)]
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)


def pageTestF (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && nodeTestF b u a w l e i x && chainF b u a w l e i x xs

end Aster71.Swell
end
end FacetChain

section MixedChain
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def cutTestB (c m n t x y z r : ℕ) : Bool :=
  Nat.ble (969 * (m + n * x) * (y * z) + t * (x * r) + 1) (c * (x * r) * (y * z))

theorem cutTestB_eq (c m n t x y z r : ℕ) :
    cutTestB c m n t x y z r = cutTest c m n t x y z r := by
  unfold cutTestB cutTest
  cases hq : Nat.ble (969 * (m + n * x) * (y * z) + t * (x * r) + 1) (c * (x * r) * (y * z))
  · symm; rw [decide_eq_false_iff_not]; intro hlt
    have := Nat.ble_eq.mpr hlt; rw [hq] at this; exact Bool.false_ne_true this
  · symm; rw [decide_eq_true_eq]; exact Nat.ble_eq.mp hq

def nodeTestPre (c m n cap t1 t2 e k y : ℕ) : Bool :=
  let m₀ := 969 * (m + n)
  let d := y - 969 * k
  Nat.ble (969 * k + 1) y && Nat.ble y cap &&
  cutTestB c m₀ n t1 y d y y &&
  cutTestB c m₀ n t2 y d e y

def nodeTestFPre (c m n cap t1 hm1 e k y : ℕ) : Bool :=
  let m₀ := 969 * (m + n)
  let d := y - 969 * k
  Nat.ble 1 k && Nat.ble (969 * k + 1) y && Nat.ble y cap &&
  cutTestB c m₀ n (39 * t1) y d (38*y + 40*969*k) y &&
  cutTestB c m₀ n (39*969*hm1*y) y d ((38*y + 40*969*k)*e) y

theorem nodeTestPre_eq (b u a w l e k y : ℕ) :
    let m := both b u a w l
    nodeTestPre (cash b u) m (drift b u l) (969 * l) (969 * m * 47282) (969 * m * hazard u) e k y =
    nodeTest b u a w l e k y := by
  have heq : (Nat.ble (969 * k + 1) y && Nat.ble y (969 * l)) = decide (969 * k < y ∧ y ≤ 969 * l) := by
    by_cases h1 : 969 * k < y <;> by_cases h2 : y ≤ 969 * l
    · rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, decide_eq_true_eq.mpr ⟨h1, h2⟩]; rfl
    · have hb2 : Nat.ble y (969 * l) = false := by cases hq : Nat.ble y (969 * l); rfl; exact absurd (Nat.ble_eq.mp hq) h2
      rw [Nat.ble_eq.mpr h1, hb2, decide_eq_false_iff_not.mpr (fun h => h2 h.2)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.1)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.1)]; rfl
  dsimp only [nodeTestPre, nodeTest]
  rw [heq, cutTestB_eq, cutTestB_eq]

theorem nodeTestFPre_eq (b u a w l e k y : ℕ) :
    let m := both b u a w l
    nodeTestFPre (cash b u) m (drift b u l) (969 * l) (969 * m * 47282) (m * hazard u) e k y =
    nodeTestF b u a w l e k y := by
  have heq : (Nat.ble 1 k && Nat.ble (969 * k + 1) y && Nat.ble y (969 * l)) =
      decide (0 < k ∧ 969 * k < y ∧ y ≤ 969 * l) := by
    by_cases h0 : 0 < k <;> by_cases h1 : 969 * k < y <;> by_cases h2 : y ≤ 969 * l
    · rw [Nat.ble_eq.mpr h0, Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, decide_eq_true_eq.mpr ⟨h0, h1, h2⟩]; rfl
    · have hb2 : Nat.ble y (969 * l) = false := by cases hq : Nat.ble y (969 * l); rfl; exact absurd (Nat.ble_eq.mp hq) h2
      rw [Nat.ble_eq.mpr h0, Nat.ble_eq.mpr h1, hb2, decide_eq_false_iff_not.mpr (fun h => h2 h.2.2)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [Nat.ble_eq.mpr h0, hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.2.1)]; rfl
    · have hb1 : Nat.ble (969 * k + 1) y = false := by cases hq : Nat.ble (969 * k + 1) y; rfl; exact absurd (Nat.ble_eq.mp hq) h1
      rw [Nat.ble_eq.mpr h0, hb1, decide_eq_false_iff_not.mpr (fun h => h1 h.2.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
    · have hb0 : Nat.ble 1 k = false := by cases hq : Nat.ble 1 k; rfl; exact absurd (Nat.ble_eq.mp hq) h0
      rw [hb0, decide_eq_false_iff_not.mpr (fun h => h0 h.1)]; rfl
  dsimp only [nodeTestFPre, nodeTestF]
  rw [heq, cutTestB_eq, cutTestB_eq] <;> simp only [Nat.mul_assoc]

def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMixLoop (c m n cap t1 t2 hm1 e lim : ℕ) : Bool → Bool → ℕ → ℕ → List Node → Bool
  | ok0, okF0, i, _, [] => Nat.ble lim i && (ok0 || okF0)
  | ok0, okF0, i, x, ⟨j, y⟩ :: xs =>
    let ok1 := nodeTestPre c m n cap t1 t2 e j y
    let okF1 := nodeTestFPre c m n cap t1 hm1 e j y
    Nat.ble (i + 1) j && Nat.ble x y &&
    ((ok0 && ok1) || (okF0 && okF1)) &&
    chainMixLoop c m n cap t1 t2 hm1 e lim ok1 okF1 j y xs

def chainMix (b u a w l e i x : ℕ) (xs : List Node) : Bool :=
  let c := cash b u
  let m := both b u a w l
  let n := drift b u l
  let cap := 969 * l
  let hm1 := m * hazard u
  let t1 := 969 * m * 47282
  let t2 := 969 * hm1
  let lim := u * w / (6 * radius u)
  let ok0 := nodeTestPre c m n cap t1 t2 e i x
  let okF0 := nodeTestFPre c m n cap t1 hm1 e i x
  chainMixLoop c m n cap t1 t2 hm1 e lim ok0 okF0 i x xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  unfold chainMix at h
  dsimp only at h
  suffices ∀ (xs : List Node) (i x : ℕ) (ok0 okF0 : Bool),
      (ok0 = true → Offer b u a w l e i x) →
      (okF0 = true → OfferF b u a w l e i x) →
      chainMixLoop (cash b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (969 * (both b u a w l * hazard u))
        (both b u a w l * hazard u)
        e (u * w / (6 * radius u)) ok0 okF0 i x xs = true →
      ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
        (Offer b u a w l e s z ∨ OfferF b u a w l e s z) from
    this xs i x _ _
      (fun ho => node_sound he ((nodeTestPre_eq b u a w l e i x).symm.trans (by simpa [Nat.mul_assoc] using ho)))
      (fun ho => node_soundF he ((nodeTestFPre_eq b u a w l e i x).symm.trans ho)) h
  intro xs
  induction xs with
  | nil =>
    intro i x ok0 okF0 h0 hF0 hlp
    rw [chainMixLoop, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hlp
    refine ⟨i, x, hk.trans hlp.1, by rw [march]; linarith, hlp.2.imp h0 hF0⟩
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    intro i x ok0 okF0 h0 hF0 hlp
    unfold chainMixLoop at hlp
    dsimp only at hlp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hlp
    obtain ⟨⟨⟨hi, hx⟩, hpair⟩, hrest⟩ := hlp
    have h1 : nodeTestPre (cash b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (969 * (both b u a w l * hazard u)) e j y = true →
        Offer b u a w l e j y :=
      fun ho => node_sound he ((nodeTestPre_eq b u a w l e j y).symm.trans (by simpa [Nat.mul_assoc] using ho))
    have hF1 : nodeTestFPre (cash b u) (both b u a w l) (drift b u l) (969 * l)
        (969 * both b u a w l * 47282) (both b u a w l * hazard u) e j y = true →
        OfferF b u a w l e j y :=
      fun ho => node_soundF he ((nodeTestFPre_eq b u a w l e j y).symm.trans ho)
    rw [march]
    split
    next hkj =>
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := Offer.segment he hi hx hkj (h0 ha) (h1 hb)
        exact ⟨s, z, hks, hz, Or.inl ho⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := OfferF.segment he hi hx hkj (hF0 ha) (hF1 hb)
        exact ⟨s, z, hks, hz, Or.inr ho⟩
    exact ih j y _ _ h1 hF1 hrest

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell
end
end MixedChain
end AgMerge_FacetCurve

section AgMerge_DoubleGuard
set_option autoImplicit false

section DoubleGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

open DoubleCut

variable {Z₀ J M : ℕ}

theorem pair_total (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈roofC φ l a b Z₀ J M n) (i : ℕ) :
    Ribbon φ (fun _ => 1) (f.coeff i) (copies h f) a := by
  apply ribbon_factor hφ hh hf _ i
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (strip_memC.mp (tail_memC.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩


theorem pair_cap (hp : h∈roofC φ r a b Z₀ J M (n+1)) :
    cloud E h≤sheet φ (DoubleCut.rate M) (DoubleCut.rate M) n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap (DoubleCut.rate M) n P := fun x hx =>
    Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hP x hx)).2.2.2.2
  exact ⟨P,hv,hv,he⟩

theorem pair_guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : 6*n < 6*l*(k+1))
    (hh : h≠0) (hr : h∈roofC φ r a b Z₀ J M (n+1))
    (hM : M=2 ∨ M=3) (hW : spanIndex M H=2*M) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (pair_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have h₂ : DoubleCut.rate M 2=2 := by rcases hM with rfl|rfl <;> decide
  have h₃ : DoubleCut.rate M 3=M := by rcases hM with rfl|rfl <;> decide
  have hc : Cut φ 2 (DoubleCut.rate M) (2*M) :=
    make_cut (by decide) (by omega) (by omega) (Koala73.Loom.cap_equiv.mp hW.le)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (pair_cap hr) i) (trans_block hx hi)
  rw [h₂,h₃,mul_comm _ (2*M)] at hw
  have he := Nat.le_of_mul_le_mul_left hw (by omega)
  have := (Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*copies h f ≤ 6*n by
    rw [mul_assoc];omega)
  exact hu.not_ge this
end Aster71.Plane
end
end
end DoubleGuard

section BevelRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {L δ i' h' k' : ℕ}

structure WindowFit (a w z q₀ : ℕ) : Prop where
  cap : Clipped.Fits a w z
  large : 2*z+2≤q₀
  small : 2*q₀≤w
  short : w≤2*q₀+z

def fitD (a w z q₀ : ℕ) :=
  fitsTest a w z && decide (2*z+2≤q₀ ∧ 2*q₀≤w ∧ w≤2*q₀+z)

theorem fitD_sound (h : fitD a w z q₀=true) : WindowFit a w z q₀ := by
  simp only [fitD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fits_sound h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def countD (a w z q₀ r₀ b u t : ℕ) :=
  DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def rowSeries (f : ℕ → ℕ) (w u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => f (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := max r (stop w u q j)
    Contact.loop (fun n =>
      let t := r+n
      f t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      rowSeries f w u q s j y xs

theorem rowSeries_eq (f : ℕ → ℕ) (hq : 0<q) (hr : r≤w+1) (i x : ℕ) (xs : List Node) :
    rowSeries f w u q r i x xs =
      ∑ t ∈ Ico r (w+1),f t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    have hi : r≤max r (stop w u q j) := le_max_left _ _
    have he : stop w u q j≤w+1 := min_le_left ..
    have hs : max r (stop w u q j)≤w+1 := max_le hr he
    rw [rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn; omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hb,ht⟩ := mem_Ico.mp ht
      have hj := (le_max_right r (stop w u q j)).trans hb
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

end Aster71.Swell
end
end BevelRows
end AgMerge_DoubleGuard

section AgMerge_BevelQuartic
set_option autoImplicit false

section BevelQuartic
/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def Cubic (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ A B C D : ℤ, ∀ k<n, f k = A+B*(k:ℤ)+C*(k:ℤ)^2+D*(k:ℤ)^3

theorem Cubic.zero {f : ℕ → ℤ} (h : ∀ k<n, f k=0) : Cubic n f := by
  exact ⟨0,0,0,0,fun k hk => by rw [h k hk];ring⟩

theorem Cubic.sub {f g : ℕ → ℤ} (hf : Cubic n f) (hg : Cubic n g) :
    Cubic n (fun k => f k-g k) := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  obtain ⟨e,h,i,j,hg⟩ := hg
  exact ⟨a-e,b-h,c-i,d-j,fun k hk => by dsimp only;rw [hf k hk,hg k hk];ring⟩

def newtonSum (n a b c d e : ℤ) :=
  n * (((((n - 15) * n + 85) * n - 225) * n + 274) * a
    - (n - 1) * ((((4 * n - 51) * n + 219) * n - 326) * b
    - (n - 2) * (((6 * n - 57) * n + 137) * c
    - (n - 3) * ((4 * n - 21) * d
    - (n - 4) * e))))

theorem newton_eval (a b c d e : ℤ) (n : ℕ) :
    let f := fun k : ℕ => a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
    120*(∑ k ∈ range n,f k) = newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4) := by
  dsimp only
  induction n with
  | zero => simp [newtonSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold newtonSum
    push_cast
    ring

def quadrature (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 120 * f 0
  | 2 => 120 * (f 0 + f 1)
  | 3 => 120 * (f 0 + f 1 + f 2)
  | 4 => 120 * (f 0 + f 1 + f 2 + f 3)
  | n + 5 => newtonSum (n + 5 : ℕ) (f 0) (f 1) (f 2) (f 3) (f 4)

theorem quadrature_eq {f : ℕ → ℤ} (hf : Cubic n f) (x y : ℤ) :
    120*(∑ k ∈ range n,f k*(x+y*(k:ℤ))) =
      quadrature (fun k => f k*(x+y*(k:ℤ))) n := by
  by_cases h : n≤4
  · interval_cases n <;> simp only [sum_range_succ,sum_range_zero,quadrature] <;> push_cast <;> ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
  rw [Nat.add_comm] at hf ⊢
  obtain ⟨a,b,c,d,hf⟩ := hf
  let g := fun k : ℕ => a*x+(a*y+b*x)*(k:ℤ)+(b*y+c*x)*(k:ℤ)^2+(c*y+d*x)*(k:ℤ)^3+(d*y)*(k:ℤ)^4
  have he (k : ℕ) (hk : k<m+5) : f k*(x+y*(k:ℤ))=g k := by
    rw [hf k hk]
    unfold g
    ring
  rw [sum_congr rfl (fun k hk => he k (mem_range.mp hk))]
  unfold quadrature
  dsimp only
  rw [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
  exact newton_eval _ _ _ _ _ (m+5)

def many (n h r : ℕ) := (n+h-1-r)/h

theorem within (hh : 0<h) (hr : r<h) :
    k<many n h r ↔ r+h*k<n := by
  unfold many
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
  omega

theorem residue_sum (f : ℕ → ℤ) (hh : 0<h) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      ∑ r ∈ range h,∑ k ∈ range (many n h r),f (r+h*k) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => z.1+h*z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,k⟩ hk
    rw [mem_sigma,mem_range,mem_range] at hk
    exact mem_range.mpr ((within hh hk.1).mp hk.2)
  · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
    simp only [mem_sigma,mem_range] at hk hj
    change r+h*k=s+h*j at he
    have hs := congrArg (·%h) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
      Nat.mod_eq_of_lt hj.1] at hs
    subst s
    exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
  · intro k hk
    have hr : k%h<h := Nat.mod_lt _ hh
    have he := Nat.mod_add_div k h
    refine ⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((within hh hr).mpr ?_)⟩,he⟩
    rw [he]
    exact mem_range.mp hk

end Aster71.Swell
end
end BevelQuartic

section BevelGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def Series (f : ℕ → ℤ) (h i j : ℕ) :=
  ∀ r<h, Cubic (many (j-i) h r) (fun k => f (i+r+h*k))

theorem Series.sub {f g : ℕ → ℤ} (hf : Series f h i j) (hg : Series g h i j) :
    Series (fun k => f k-g k) h i j := fun r hr => (hf r hr).sub (hg r hr)

def iSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => iSum f k + f k

theorem iSum_eq (f : ℕ → ℤ) (n : ℕ) : iSum f n = ∑ k ∈ range n,f k := by
  induction n with
  | zero => simp [iSum]
  | succ n ih => rw [iSum,ih,sum_range_succ]

def gridSum (f : ℕ → ℤ) (h i j : ℕ) (A B : ℤ) :=
  iSum (fun r =>
    quadrature (fun k => let t := i+r+h*k; f t*(A+B*t)) (many (j-i) h r)) h

theorem grid_eq {f : ℕ → ℤ} (hh : 0<h) (hf : Series f h i j) (A B : ℤ) :
    120*(∑ t ∈ Ico i j,f t*(A+B*t)) = gridSum f h i j A B := by
  rw [sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  have he (k : ℕ) : A+B*(↑(i+(r+h*k)):ℤ) = A+B*(↑(i+r):ℤ)+B*h*k := by push_cast;ring
  have hv := quadrature_eq (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
  dsimp only at hv ⊢
  simp_rw [←add_assoc i r]
  simp_rw [←add_assoc i r] at he
  simp_rw [he]
  exact hv

def LinearOn (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a b : ℤ, ∀ k<n, (f k:ℤ) = a+b*k

theorem LinearOn.integrate {f g t : ℕ → ℕ} (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => DoubleCut.integrated (f k) (g k) (t k)) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,x,ht⟩ := ht
  let A := 6*c*a+9*c+7+3*e*a-e^2-3*e*c-3*a^2
  let B := 6*(c*b+d*a)+9*d+3*(e*b+x*a)-2*e*x-3*(e*d+x*c)-6*a*b
  let C := 6*d*b+3*x*b-x^2-3*x*d-3*b^2
  refine ⟨e*A,x*A+e*B,x*B+e*C,x*C,fun k hk => ?_⟩
  dsimp only [DoubleCut.integrated,A,B,C]
  rw [hf k hk,hg k hk,ht k hk]
  ring

theorem LinearOn.triple {f g t : ℕ → ℕ} (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => 3*(f k:ℤ)*g k*t k) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,x,ht⟩ := ht
  refine ⟨3*a*c*e,3*(b*c*e+a*d*e+a*c*x),3*(b*d*e+a*d*x+b*c*x),3*b*d*x,fun k hk => ?_⟩
  dsimp only
  rw [hf k hk,hg k hk,ht k hk]
  ring

theorem Cubic.congr {f g : ℕ → ℤ} (hf : Cubic n f) (h : ∀ k<n, g k=f k) : Cubic n g := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  exact ⟨a,b,c,d,fun k hk => (h k hk).trans (hf k hk)⟩

end Aster71.Swell
end
end BevelGrid
end AgMerge_BevelQuartic

section AgMerge_BevelGridTwo
set_option autoImplicit false

section BevelGridTwo
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def clearRow (a w z p v q t : ℕ) : ℤ := 6*(DoubleCut.volume a w z p v q t : ℤ)

def twoInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+2*p < i ∨ (q ≤ i ∧ j≤q+2*p+1 ∧
    (j≤q+2*z+1 ∨ (q+2*z ≤ i ∧ j+z≤q+w+1) ∨ q+w ≤ i+z)))

theorem two_formula (ha : w≤a) (hq : q≤t) (hw : t≤q+w) (hp : t≤q+2*p)
    (he : (t-q)%2=0) :
    clearRow a w z p 2 q t = integrated (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (choices w z (t-q)) := by
  have h : t-q≤w := by omega
  rw [clearRow,DoubleCut.volume,ite_eq_left hq,ite_eq_left rfl,←two_closed ha,
    two_sum h he (by omega),families ha h he (by unfold choices;omega)]

theorem two_series (ha : WindowFit a w z p) (hc : twoInterval w z p q i j=true) :
    Series (clearRow a w z p 2 q) 2 i j := by
  have hw := ha.cap.tall
  have hz := ha.cap.deep
  have hp := ha.small
  intro r hr
  let n := many (j-i) 2 r
  have reach (k : ℕ) (hk : k<n) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rw [twoInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+2*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
      show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
  by_cases he : (i+r-q)%2=0
  · let f := fun k => i+r+2*k-q
    have A : LinearOn n (fun k => w-f k) := by
      refine ⟨(w:ℤ)-↑(i+r-q),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have B : LinearOn n (fun k => a-f k/2) := by
      refine ⟨(a:ℤ)-↑((i+r-q)/2),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have C : LinearOn n (fun k => choices w z (f k)) := by
      rcases hs with h|⟨h,g⟩|h
      · refine ⟨↑((i+r-q)/2+1),1,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨↑(z+1),0,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨(w:ℤ)-↑(i+r-q)+1,-2,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
    refine (A.integrate B C).congr fun k hk => ?_
    have := reach k hk
    exact two_formula hw (by omega) (by omega) (by omega) (by omega)
  refine Cubic.zero fun k hk => ?_
  simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
    show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]

end Aster71.Swell
end
end BevelGridTwo

section BevelGridThree
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

theorem triple_vol (ha : w≤a) (z p t : ℕ) :
    2*vol3 a w z p t = (w+1-t)*DoubleCut.length z p t*(2*a+1+DoubleCut.start p t+DoubleCut.length z p t-w) := by
  rw [←three_closed ha,three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+DoubleCut.start p t-w+1+2*i) := by
    intro i hi
    refine DoubleCut.descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=DoubleCut.start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+DoubleCut.start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,DoubleCut.ascending,
      mul_assoc,show 2*a+1+DoubleCut.start p t-w+length z p t=2*a+1+DoubleCut.start p t+length z p t-w by omega]
  exact he

def threeInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+w < i ∨ (q ≤ i ∧ j≤q+w+1 ∧
    (j≤q+3*z+1 ∨ (q+3*z ≤ i ∧ j≤q+2*p+1) ∨ q+2*p ≤ i)))

theorem three_series (ha : WindowFit a w z p) (hc : threeInterval w z p q i j=true) :
    Series (clearRow a w z p 3 q) 6 i j := by
  have hw := ha.cap.tall
  have hz := ha.large
  have hp := ha.short
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [threeInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+6*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
      ite_false,vol3,show w+1-(i+r+6*k-q)=0 by omega,zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero]
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length z p (f k)) := by
    rcases hs with h|⟨h,g⟩|h
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),-3,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
  have S : LinearOn n (fun k => DoubleCut.start p (f k)) := by
    by_cases h : j≤q+2*p+1
    · refine ⟨↑((i+r-q)%2),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.start]
      omega
    refine ⟨↑(i+r-q-2*p),6,fun k hk => ?_⟩
    dsimp only [f,DoubleCut.start]
    omega
  have F : LinearOn n (fun k => 2*a+1+DoubleCut.start p (f k)+DoubleCut.length z p (f k)-w) := by
    obtain ⟨s,t,hs⟩ := S
    obtain ⟨l,m,hl⟩ := L
    refine ⟨2*a+1+s+l-w,t+m,fun k hk => ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
    push_cast
    ring
  refine (A.triple L F).congr fun k hk => ?_
  dsimp only [clearRow,f]
  rw [DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),ite_eq_right (by decide : ¬(3:ℕ)=2)]
  have he := congrArg (fun m : ℕ => (m:ℤ)) (triple_vol hw z p (i+r+6*k-q))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linear_combination 3*he

end Aster71.Swell
end
end BevelGridThree
end AgMerge_BevelGridTwo

section AgMerge_BevelRate
set_option autoImplicit false

section BevelRate
/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

structure RowPlan where
  eval : ℕ → ℤ
  stride : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ

namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}

structure Sound (P : RowPlan) (g : ℕ → ℕ) : Prop where
  pos : 0<P.stride
  clear : ∀ t, P.eval t=6*(g t:ℤ)
  series : ∀ i j, P.valid i j=true → Series P.eval P.stride i j

def leaf (P : RowPlan) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  (gridSum P.eval P.stride i j A B).toNat / (720*d)

theorem leaf_sound (h : P.Sound g) (hc : P.valid i j=true) (hd : 0<d)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ P.leaf i j A B d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<720*d)).mpr
  apply Int.ofNat_le.mp
  rw [Int.toNat_of_nonneg] <;> rw [←grid_eq h.pos (h.series i j hc)]
  · rw [Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
    refine sum_le_sum fun t ht' => ?_
    rw [h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
    linear_combination 720*hx
  · refine mul_nonneg (by decide) (sum_nonneg fun t ht' => ?_)
    rw [h.clear]
    exact mul_nonneg (by positivity) ((by positivity : (0:ℤ) ≤ R t*(d:ℤ)).trans (ht t ht'))

def add : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none

theorem add_some {p q : Option ℕ} (h : add p q=some c) :
    ∃ a b,p=some a ∧ q=some b ∧ c=a+b := by
  cases p <;> cases q <;> simp [add] at *
  exact h.symm

def splitSum (P : RowPlan) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.leaf i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
    else P.splitSum j A B d i ks

theorem split_sound (h : P.Sound g) (hd : 0<d) (hh : P.splitSum j A B d i ks=some c)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

end RowPlan
end Aster71.Swell
end
end BevelRate

section BevelMarch
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {xs : List Node}

def constantSum (P : RowPlan) (s t x : ℕ) := P.splitSum t x 0 1 s P.breaks

theorem constant_sound (h : P.Sound g) (hh : P.constantSum s t x=some c) :
    (∑ k ∈ Ico s t,g k*x) ≤ c := by
  refine split_sound h (by decide : 0<1) hh (R:=fun _ => x) ?_
  intro k hk
  simp

def chordSum (P : RowPlan) (s t i x j y : ℕ) :=
  let a := min t (max s i)
  let d := j-i
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*d-(i:ℤ)*b) b d a P.breaks)

theorem chord_sound (h : P.Sound g) (hs : s≤t) (hi : i<j)
    (hh : P.chordSum s t i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(k-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s i)
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (by omega : 0<j-i) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    try dsimp only [a] at hk
    simp [show k-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤k := by dsimp only [a] at hk;omega
  have hb : (↑((k-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(k-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((k-i)*(y-x)) (j-i)
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add]
  linear_combination hb

def full (P : RowPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (min (w+1) (j+1))
    if i<j then add (P.chordSum s r i x j y) (P.full w r j y xs) else none

theorem full_sound (h : P.Sound g) (hs : s≤w+1) (hh : P.full w s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*march k i x xs) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [full] at hh
    split at hh
    · rename_i hi
      let r := max s (min (w+1) (j+1))
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (chord_sound h ha hi hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        try dsimp only [r] at hk
        rw [march,ite_eq_left (by omega : k≤j)]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      try dsimp only [r] at hk
      rw [march,ite_eq_right (by omega : ¬k≤j)]
    contradiction

end RowPlan
end Aster71.Swell
end
end BevelMarch
end AgMerge_BevelRate

section AgMerge_MixedTotal
set_option autoImplicit false

section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable {a b u w t : ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain (a w t : ℕ) :=
  let z := w+t/2-2*t
  let n := min (t/2+1) (w+t/2+1-2*t)
  let h := 2*(a-(t-t/2))+2
  n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w t = vol a w t := by
  let z := rem w t
  let n := length w t
  let h := 2*(a-cut t)+2
  have hz : z ≤ h := by unfold h z rem cut;omega
  let L := 6*(z+1)*(h-z)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ) = ↑(h-z) := by unfold h at *;omega
  have he : integrated z (↑(h-z:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w b u q t : ℕ) :=
  plain a w t - (if q ≤ t then plain (a-b) (w-u) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows

namespace Aster71.Swell
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}
open Finset
theorem cropRow (i x : ℕ) (xs : List Node) (a w b u : ℕ) :
    rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
    rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+t/2+1-2*t = 0 := by omega
  have hz : LinearRows.plain a w t = 0 := by
    simp only [LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [LinearRows.simple,hz,Nat.zero_sub,zero_mul]

end Aster71.Swell
end
end MixedTotal

section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def planD (b a w z p r : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
  stride := if r=2 then 2 else 6
  valid := fun i j => if r=2 then
    twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
    else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
  breaks := cuts

def OrderedD (b a w z p r : ℕ) := ∀ t : ℕ,
    (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card ≤ (rowC a w z p r 0 t).card

theorem planD_sound (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r)) (ho : OrderedD b a w z p r) :
    (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)) := by
  constructor
  · simp only [planD]
    split <;> decide
  · intro t
    simp only [planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
  · intro i j hh
    rcases hr with rfl|rfl
    · simp only [planD,ite_true,Bool.and_eq_true] at hh ⊢
      exact (two_series ha hh.1).sub (two_series ht hh.2)
    simp only [planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

theorem bankD (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r))
    (hs : (planD b a w z p r cuts).full w 0 i x xs=some c)
    (ho : OrderedD b a w z p r) :
    (∑ t ∈ range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t) ≤ c := by
  have he := RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
  rw [←range_eq_Ico] at he
  simp only [bdr,show 6*radius 6=6 by decide,show ∀ t:ℕ,6*t/6=t by intro t;omega]
  exact he

end Aster71.Swell
end
end BevelBank

section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure Card (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem card (h : pageMix b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    Card b u a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive hk ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

structure CardC (b u a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (r t)

theorem cardC (h : pageMix b u a w l e i x xs=true) (hu : 0<u)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,fun t ht => bdr_mix ha.positive le_rfl ht hc⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

def withinCardCost (c : ℕ) (o : Option ℕ) : Bool :=
  match o with
  | none => false
  | some z => decide (z≤c)

theorem withinCardCost_sound {o : Option ℕ} (h : withinCardCost c o=true) :
    ∃ z, o=some z ∧ z≤c := by
  cases o with
  | none => contradiction
  | some z => exact ⟨z,rfl,of_decide_eq_true h⟩

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : withinCardCost c ((planD b a w z p r cuts).full w 0 i x xs)=true) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  obtain ⟨c₀,hc₀,hcost⟩ := withinCardCost_sound hs
  exact ⟨ha,hr,fun ho => ⟨bdr 6 6 i x xs,(bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hc₀ ho).trans hcost,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩

def MixedLin (b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

structure CardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u a w l e t (r t)

theorem cardM (h : pageMix b 6 a w l e i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    CardM b 6 a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := march_mix ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end BevelCards
end AgMerge_MixedTotal

section AgMerge_OrdinaryGrid
set_option autoImplicit false

section OrdinaryGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Koala73.Geometry.Halyard71
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval (a w q t : ℕ) : ℤ :=
  if q ≤ t then
    let z := t-q
    ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
  else 0

theorem plainEval_eq (ha : w≤a) (q t : ℕ) :
    plainEval a w q t = 6*((Banner.row a w q t).card:ℤ) := by
  rw [slices,plainEval]
  split
  · rw [tail_sum]
    have he (t : ℕ) :
        2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
          (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
      rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
        mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
    dsimp only
    rw [←he]
    push_cast
    ring
  simp

def ordinarySlice (w q i j : ℕ) := decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q+w+1))

theorem ordinary_eval_series (ha : w≤a) (hc : ordinarySlice w q i j=true) :
    Series (plainEval a w q) 6 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j-i) 6 r) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [ordinarySlice,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨hi,hj⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainEval,show ¬ q ≤ i+r+6*k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [plainEval,show q ≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
  let z := i+r-q
  let A : ℤ := ↑(w+1-z)
  let B : ℤ := ↑(num z)
  let C : ℤ := ↑(2*a+1+z%2+num z-w)
  refine ⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
  intro k hk
  have ht := reach k hk
  have hz : i+r+6*k-q=z+6*k := by unfold z;omega
  have hm : num (z+6*k)=num z+k := by unfold num;omega
  have hw : (↑(w+1-(z+6*k)):ℤ)=A-6*k := by unfold A z;omega
  have ht' : (↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k := by
    rw [hm]
    unfold C
    omega
  simp only [plainEval,ite_eq_left (by omega : q ≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
  rw [hm,Nat.cast_add]
  unfold B
  ring

theorem shift_order (hb : b ≤ a) (hu : u ≤ w) (hq : q ≤ u)
    (h : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b) (t : ℕ) :
    (Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card := by
  obtain ⟨c,d,he,hd⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun x _ x' _ he => add_right_cancel he)
  intro x hx
  change x ∈ Banner.row (a-b) (w-u) q t at hx
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
  change x+y ∈ Banner.row a w 0 t
  rw [Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def ordinaryPlan (a w b u q : ℕ) : RowPlan where
  eval := fun t => plainEval a w 0 t - plainEval (a-b) (w-u) q t
  stride := 6
  valid := fun i j => ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
  breaks := [q,w-u+q+1]

theorem ordinaryPlan_sound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : q ≤ u) (h : ∃ c d : ℕ,2*c+3*d=q ∧ c+d ≤ b) :
    (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    simp only [ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
      Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
  intro i j hh
  simp only [ordinaryPlan,Bool.and_eq_true] at hh ⊢
  exact (ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)

end Aster71.Swell
end
end OrdinaryGrid

section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
namespace RowPlan
variable {P : RowPlan} {g : ℕ → ℕ} {xs : List Node}

def ramp (P : RowPlan) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem threshold (hq : 0<q) (hd : 0<d) :
    (i*d+q-1)/q ≤ k ↔ i ≤ q*k/d := by
  rw [Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
    Nat.succ_mul,Nat.mul_comm k q]
  omega

theorem ramp_sound (h : P.Sound g) (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d)
    (hh : P.ramp s t q d i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s ((i*d+q-1)/q))
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hh : ¬i≤q*k/d := by
      rw [←threshold hq hd]
      try dsimp only [a] at hk
      omega
    simp [show q*k/d-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤q*k/d := by rw [←threshold hq hd];dsimp only [a] at hk;omega
  have hb : (↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(q*k/d-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
  have hc : (↑(q*k/d):ℤ)*d ≤ ↑q*k := by exact_mod_cast Nat.div_mul_le_self (q*k) d
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add,Nat.cast_mul]
  have h₁ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
  have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
  linear_combination h₁ + h₂

def scaled (P : RowPlan) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none

theorem scaled_sound (h : P.Sound g) (hs : s≤w+1) (hq : 0<q)
    (hh : P.scaled w u q s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [bdr,march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [scaled] at hh
    split at hh
    · rename_i hi
      let r := max s (stop w u q j)
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      have hd : 0<6*radius u := by unfold radius;split <;> decide
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have ht' := (stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only [r] at hk; omega)
        rw [bdr,march,ite_eq_left ht']
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have ht' := mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only [r] at hk; omega)
      rw [bdr,march,ite_eq_right ht',bdr]
    contradiction

end RowPlan
end Aster71.Swell
end
end ScaledMarch

section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def plainCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem plain_bound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : plainCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  unfold plainCheck at hok
  split at hok
  · contradiction
  rename_i z hz
  rw [decide_eq_true_eq] at hok
  rw [rowSeries_eq _ hq (Nat.zero_le _)]
  have hs := RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
  simp_rw [count_eq ha ht] at hs
  exact hs.trans hok

theorem plainCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → plainCheck a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end Aster71.Swell
end
end OrdinaryBank
section CroppedBank
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Clipped Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def evalC (a w z q t : ℕ) : ℤ :=
  plainEval a w q t - plainEval (a - (z + 1)) (w - 3 * (z + 1)) (q + 3 * (z + 1)) t

theorem evalC_eq (hf : Clipped.Fits a w z) (q t : ℕ) :
    evalC a w z q t = 6 * ((rowC a w z q t).card : ℤ) := by
  have h1 := plainEval_eq hf.tall q t
  have h2 := plainEval_eq hf.small (q + 3 * (z + 1)) t
  have hs := row_size hf q t
  rw [evalC, h1, h2, hs]
  push_cast
  ring

def croppedSlice (w z q i j : ℕ) : Bool :=
  ordinarySlice w q i j && ordinarySlice (w - 3 * (z + 1)) (q + 3 * (z + 1)) i j

theorem evalC_series (hf : Clipped.Fits a w z) (hc : croppedSlice w z q i j = true) :
    Series (evalC a w z q) 6 i j := by
  rw [croppedSlice, Bool.and_eq_true] at hc
  exact (ordinary_eval_series hf.tall hc.1).sub (ordinary_eval_series hf.small hc.2)

theorem shift_orderC (hb : b ≤ a) (hu : u ≤ w) (hz : 2 ≤ z)
    (h : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2) (t : ℕ) :
    (rowC (a - b) (w - u) (z - 2) u t).card ≤ (rowC a w z 0 t).card := by
  obtain ⟨c, d, he, hd, hd2⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x + y) ?_ (fun x _ x' _ he => add_right_cancel he)
  intro x hx
  change x ∈ rowC (a - b) (w - u) (z - 2) u t at hx
  rw [rowC, mem_filter, Contact.entry, ord_eq, deg_eq, Banner.tail_eq] at hx
  change x + y ∈ rowC a w z 0 t
  rw [rowC, mem_filter, Contact.entry, ord_eq, deg_eq, Banner.tail_eq]
  simp only [y, Finsupp.add_apply, Finsupp.single_apply]
  norm_num at *
  omega

def croppedPlan (a w z b u : ℕ) : RowPlan where
  eval := fun t => evalC a w z 0 t - evalC (a - b) (w - u) (z - 2) u t
  stride := 6
  valid := fun i j => croppedSlice w z 0 i j && croppedSlice (w - u) (z - 2) u i j
  breaks := [u, 3 * (z + 1), u + 3 * (z - 1), w + 1]

theorem croppedPlan_sound (hf₁ : Clipped.Fits a w z) (hf₂ : Clipped.Fits (a - b) (w - u) (z - 2))
    (hb : b ≤ a) (hu : u ≤ w) (hz : 2 ≤ z)
    (h : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2) :
    (croppedPlan a w z b u).Sound (Clipped.incrementC a w z b u u) := by
  refine ⟨Nat.succ_pos 5, ?_, ?_⟩
  · intro t
    simp only [croppedPlan, evalC_eq hf₁, evalC_eq hf₂, Clipped.incrementC,
      Nat.cast_sub (shift_orderC hb hu hz h t), mul_sub]
  · intro i j hh
    simp only [croppedPlan, Bool.and_eq_true] at hh ⊢
    exact (evalC_series hf₁ hh.1).sub (evalC_series hf₂ hh.2)

def croppedCheck (a w z b u i x c : ℕ) (xs : List Node) : Bool :=
  match (croppedPlan a w z b u).scaled w u u 0 i x xs with
  | none => false
  | some v => Nat.ble v c

theorem cardC_plan (h : pageMix b u a w l e i x xs = true)
    (hu : 0 < u) (hb : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z)
    (hcd : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2)
    (hf₁ : fitsTest a w z = true) (hf₂ : fitsTest (a - b) (w - u) (z - 2) = true)
    (hs : croppedCheck a w z b u i x c xs = true) :
    CardC b u a w z l e c := by
  obtain ⟨ha, hc⟩ := page_basic h
  unfold croppedCheck at hs
  split at hs
  · contradiction
  rename_i v hv
  have hvc : v ≤ c := Nat.ble_eq.mp hs
  have hsum := RowPlan.scaled_sound
    (croppedPlan_sound (fits_sound hf₁) (fits_sound hf₂) hb hw hz hcd) (Nat.zero_le _) hu hv
  refine ⟨ha, bdr u u i x xs, ?_, fun t ht => bdr_mix ha.positive le_rfl ht hc⟩
  rw [← range_eq_Ico] at hsum
  exact hsum.trans hvc

end Aster71.Swell
end
end CroppedBank
section ClippedBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Banner Clipped
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def clearC (a w z q t : ℕ) : ℤ :=
  plainEval a w q t - plainEval (a - (z + 1)) (w - 3 * (z + 1)) (q + 3 * (z + 1)) t

theorem clearC_eq (ha : Clipped.Fits a w z) (q t : ℕ) :
    clearC a w z q t = 6 * ((Clipped.rowC a w z q t).card : ℤ) := by
  have h1 := plainEval_eq ha.tall q t
  have h2 := plainEval_eq ha.small (q + 3 * (z + 1)) t
  have h3 := congrArg (fun n : ℕ => (n : ℤ)) (row_size ha q t)
  simp only [Nat.cast_add] at h3
  unfold clearC
  linarith

theorem clipped_shift_order (hb : b ≤ a) (hu : u ≤ w) (hz : 2 ≤ z)
    (h : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2) (t : ℕ) :
    (Clipped.rowC (a - b) (w - u) (z - 2) u t).card ≤ (Clipped.rowC a w z 0 t).card := by
  obtain ⟨c, d, he, hcd, hd⟩ := h
  let y : Shape := Finsupp.single 2 c + Finsupp.single 3 d
  refine card_le_card_of_injOn (fun x => x + y) ?_ (fun x _ x' _ hxx => add_right_cancel hxx)
  intro x hx
  change x ∈ Clipped.rowC (a - b) (w - u) (z - 2) u t at hx
  rw [Clipped.rowC, mem_filter, entry, ord_eq, deg_eq, Banner.tail_eq] at hx
  change x + y ∈ Clipped.rowC a w z 0 t
  rw [Clipped.rowC, mem_filter, entry, ord_eq, deg_eq, Banner.tail_eq]
  simp only [y, Finsupp.add_apply, Finsupp.single_apply]
  norm_num at *
  omega

def clippedPlan (a w z b u : ℕ) : RowPlan where
  eval := fun t => clearC a w z 0 t - clearC (a - b) (w - u) (z - 2) u t
  stride := 6
  valid := fun i j =>
    ordinarySlice w 0 i j && ordinarySlice (w - 3 * (z + 1)) (3 * (z + 1)) i j &&
    ordinarySlice (w - u) u i j && ordinarySlice (w - u - 3 * (z - 1)) (u + 3 * (z - 1)) i j
  breaks := if u = 6 then [6, 3 * (z + 1)] else [u, 3 * (z + 1), u + 3 * (z - 1)]

theorem clippedPlan_sound (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a - b) (w - u) (z - 2))
    (hb : b ≤ a) (hu : u ≤ w) (hz : 2 ≤ z)
    (h : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2) :
    (clippedPlan a w z b u).Sound (Clipped.incrementC a w z b u u) := by
  refine ⟨by exact Nat.succ_pos 5, ?_, ?_⟩
  · intro t
    simp only [clippedPlan, clearC_eq ha, clearC_eq ht, Clipped.incrementC,
      Nat.cast_sub (clipped_shift_order hb hu hz h t), mul_sub]
  · intro i j hh
    simp only [clippedPlan, Bool.and_eq_true] at hh ⊢
    have hsub : z - 2 + 1 = z - 1 := by omega
    rw [← hsub] at hh
    have hs := ((ordinary_eval_series ha.tall hh.1.1.1).sub
      (ordinary_eval_series ha.small hh.1.1.2)).sub
      ((ordinary_eval_series ht.tall hh.1.2).sub
      (ordinary_eval_series ht.small hh.2))
    simpa only [clearC, zero_add] using hs

def clippedCheck (a w z b u i x c : ℕ) (xs : List Node) : Bool :=
  match (clippedPlan a w z b u).scaled w u u 0 i x xs with
  | none => false
  | some v => Nat.ble v c

theorem clippedCardC (hp : pageMix b u a w l e i x xs = true)
    (hu0 : 0 < u) (hb : b ≤ a) (hu : u ≤ w) (hz : 2 ≤ z)
    (h6 : (u = 6 ∧ 2 ≤ b) ∨ (u = 7 ∧ 3 ≤ b))
    (hf₁ : fitsTest a w z = true) (hf₂ : fitsTest (a - b) (w - u) (z - 2) = true)
    (hc : clippedCheck a w z b u i x c xs = true) :
    CardC b u a w z l e c := by
  unfold clippedCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  have hvc : v ≤ c := Nat.ble_eq.mp hc
  have hex : ∃ c d : ℕ, 2 * c + 3 * d = u ∧ c + d ≤ b ∧ d ≤ 2 := by
    rcases h6 with ⟨rfl, hb2⟩ | ⟨rfl, hb3⟩
    · exact ⟨0, 2, by omega, by omega, le_rfl⟩
    · exact ⟨2, 1, by omega, by omega, by omega⟩
  have ha := fits_sound hf₁
  have ht := fits_sound hf₂
  have hs := RowPlan.scaled_sound (clippedPlan_sound ha ht hb hu hz hex) (Nat.zero_le _) hu0 hv
  refine cardC hp hu0 hf₁ hf₂ ?_
  rw [rowSeries_eq _ hu0 (Nat.zero_le _)]
  have heq := totalC_eq ha ht u i x xs
  rw [totalC, Contact.loop_eq, range_eq_Ico] at heq
  rw [← heq]
  exact hs.trans hvc

end Aster71.Swell
end
end ClippedBank
end AgMerge_OrdinaryGrid

set_option autoImplicit false

section SixLinearRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def lineChainLoop (c m n cap t1 t2 hm1 e lim : ℕ) : Bool → Bool → ℕ → ℕ → List Node → Bool
  | ok0, okF0, i, _, [] => Nat.ble lim i && (ok0 || okF0)
  | ok0, okF0, i, x, ⟨j, y⟩ :: xs =>
    let ok1 := nodeTestPre c m n cap t1 t2 e j y
    let okF1 := nodeTestFPre c m n cap t1 hm1 e j y
    Nat.ble (i + 1) j && Nat.ble x y &&
    ((ok0 && ok1) || (okF0 && okF1)) &&
    lineChainLoop c m n cap t1 t2 hm1 e lim ok1 okF1 j y xs

def lineChain (b u a w l e i x : ℕ) (xs : List Node) : Bool :=
  let c := cash b u
  let m := both b u a 0 l
  let n := drift b u l
  let cap := 969 * l
  let hm1 := m * hazard u
  let t1 := 969 * m * 47282
  let t2 := 969 * hm1
  let lim := u * w / (6 * radius u)
  let ok0 := nodeTestPre c m n cap t1 t2 e i x
  let okF0 := nodeTestFPre c m n cap t1 hm1 e i x
  lineChainLoop c m n cap t1 t2 hm1 e lim ok0 okF0 i x xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a 0 l e s z ∨ OfferF b u a 0 l e s z) := by
  unfold lineChain at h
  dsimp only at h
  suffices ∀ (xs : List Node) (i x : ℕ) (ok0 okF0 : Bool),
      (ok0 = true → Offer b u a 0 l e i x) →
      (okF0 = true → OfferF b u a 0 l e i x) →
      lineChainLoop (cash b u) (both b u a 0 l) (drift b u l) (969 * l)
        (969 * both b u a 0 l * 47282) (969 * (both b u a 0 l * hazard u))
        (both b u a 0 l * hazard u)
        e (u * w / (6 * radius u)) ok0 okF0 i x xs = true →
      ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
        (Offer b u a 0 l e s z ∨ OfferF b u a 0 l e s z) from
    this xs i x _ _
      (fun ho => node_sound he ((nodeTestPre_eq b u a 0 l e i x).symm.trans (by simpa [Nat.mul_assoc] using ho)))
      (fun ho => node_soundF he ((nodeTestFPre_eq b u a 0 l e i x).symm.trans ho)) h
  intro xs
  induction xs with
  | nil =>
    intro i x ok0 okF0 h0 hF0 hlp
    rw [lineChainLoop, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hlp
    refine ⟨i, x, hk.trans hlp.1, by rw [march]; linarith, hlp.2.imp h0 hF0⟩
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    intro i x ok0 okF0 h0 hF0 hlp
    unfold lineChainLoop at hlp
    dsimp only at hlp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hlp
    obtain ⟨⟨⟨hi, hx⟩, hpair⟩, hrest⟩ := hlp
    have h1 : nodeTestPre (cash b u) (both b u a 0 l) (drift b u l) (969 * l)
        (969 * both b u a 0 l * 47282) (969 * (both b u a 0 l * hazard u)) e j y = true →
        Offer b u a 0 l e j y :=
      fun ho => node_sound he ((nodeTestPre_eq b u a 0 l e j y).symm.trans (by simpa [Nat.mul_assoc] using ho))
    have hF1 : nodeTestFPre (cash b u) (both b u a 0 l) (drift b u l) (969 * l)
        (969 * both b u a 0 l * 47282) (both b u a 0 l * hazard u) e j y = true →
        OfferF b u a 0 l e j y :=
      fun ho => node_soundF he ((nodeTestFPre_eq b u a 0 l e j y).symm.trans ho)
    rw [march]
    split
    next hkj =>
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := Offer.segment he hi hx hkj (h0 ha) (h1 hb)
        exact ⟨s, z, hks, hz, Or.inl ho⟩
      · obtain ⟨s, z, hks, hz, ho⟩ := OfferF.segment he hi hx hkj (hF0 ha) (hF1 hb)
        exact ⟨s, z, hks, hz, Or.inr ho⟩
    exact ih j y _ _ h1 hF1 hrest

theorem line_bound (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : lineChain b u a w l e i x xs=true) :
    Mixed b u a 0 l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := line_march he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)


def linearPage (b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain b u z w l e i x xs

theorem linearPage_basic (h : linearPage b u a w l e z i x xs=true) :
    Basics b u a w l e ∧ LinearPermit b u a w z ∧ lineChain b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u z 0 l e t (r t)

theorem lineCardM (h : linearPage b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end SixLinearRows

-- Fast O(|xs|) exact-stride piecewise-cubic quadrature for CardC and LineCardM
-- (eliminates 327k-step rowSeries loops in QuadraticHigh, SeventhCropped, Bentmix6_*).
section FastRowPlan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Contact
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

structure ScaledPlan where
  eval : ℕ → ℤ
  scale : ℕ
  stride : ℕ
  num : ℕ
  den : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ

namespace ScaledPlan
variable {P : ScaledPlan} {g R : ℕ → ℕ} {ks : List ℕ}

structure Sound (P : ScaledPlan) (g : ℕ → ℕ) : Prop where
  scale_pos : 0 < P.scale
  stride_pos : 0 < P.stride
  num_pos : 0 < P.num
  den_pos : 0 < P.den
  divides : P.den ∣ P.stride
  clear : ∀ t, P.eval t = (P.scale : ℤ) * (g t : ℤ)
  series : ∀ i j, P.valid i j = true → Series P.eval P.stride i j

def gridSumScaled (f : ℕ → ℤ) (h p q i j : ℕ) (xc ic dy d : ℤ) : ℤ :=
  iSum (fun r =>
    let t0 := i + r
    let k0 : ℤ := ↑(p * t0 / q)
    let step : ℤ := ↑(p * (h / q))
    let A := xc * d + (k0 - ic) * dy
    let B := step * dy
    quadrature (fun k => f (t0 + h * k) * (A + B * (k : ℤ))) (many (j - i) h r)) h

theorem grid_scaled_eq {f : ℕ → ℤ} (hh : 0 < h) (hq : 0 < q) (hdvd : q ∣ h)
    (hf : Series f h i j) (xc ic dy d : ℤ) :
    120 * (∑ t ∈ Ico i j, f t * (xc * d + (↑(p * t / q) - ic) * dy)) =
      gridSumScaled f h p q i j xc ic dy d := by
  rw [sum_Ico_eq_sum_range, residue_sum _ hh, mul_sum, gridSumScaled, iSum_eq]
  refine sum_congr rfl fun r hr => ?_
  have hmul : h / q * q = h := Nat.div_mul_cancel hdvd
  have hlin : ∀ k : ℕ,
      xc * d + (↑(p * (i + (r + h * k)) / q) - ic) * dy =
        (xc * d + (↑(p * (i + r) / q) - ic) * dy) + ↑(p * (h / q)) * dy * (k : ℤ) := by
    intro k
    have hdiv : p * (i + (r + h * k)) / q = p * (i + r) / q + p * (h / q) * k := by
      have harg : p * (i + (r + h * k)) = p * (i + r) + (p * (h / q) * k) * q := by
        calc p * (i + (r + h * k))
            = p * (i + r) + p * (h * k) := by ring
          _ = p * (i + r) + p * ((h / q * q) * k) := by rw [hmul]
          _ = p * (i + r) + (p * (h / q) * k) * q := by ring
      rw [harg, Nat.add_mul_div_right _ _ hq]
    rw [hdiv]
    push_cast
    ring
  have hv := quadrature_eq (hf r (mem_range.mp hr))
    (xc * d + (↑(p * (i + r) / q) - ic) * dy) (↑(p * (h / q)) * dy)
  dsimp only at hv ⊢
  simp_rw [← add_assoc i r] at hv ⊢
  have hcongr : (∑ k ∈ range (many (j - i) h r),
      f (i + r + h * k) * (xc * d + (↑(p * (i + r + h * k) / q) - ic) * dy)) =
      ∑ k ∈ range (many (j - i) h r),
        f (i + r + h * k) *
          ((xc * d + (↑(p * (i + r) / q) - ic) * dy) + ↑(p * (h / q)) * dy * (k : ℤ)) := by
    refine sum_congr rfl fun k _ => ?_
    rw [add_assoc i r (h * k), hlin k, ← add_assoc i r]
  rw [hcongr]
  exact hv

def leaf (P : ScaledPlan) (i j : ℕ) (xc ic dy : ℤ) (d : ℕ) : ℕ :=
  (gridSumScaled P.eval P.stride P.num P.den i j xc ic dy d).toNat / (120 * P.scale * d)

theorem leaf_sound (h : P.Sound g) (hc : P.valid i j = true) (hd : 0 < d) (xc ic dy : ℤ)
    (ht : ∀ t ∈ Ico i j, (R t : ℤ) * d ≤ xc * d + (↑(P.num * t / P.den) - ic) * dy) :
    (∑ t ∈ Ico i j, g t * R t) ≤ P.leaf i j xc ic dy d := by
  have hden : 0 < 120 * P.scale * d := by
    have := h.scale_pos
    positivity
  apply (Nat.le_div_iff_mul_le hden).mpr
  apply Int.ofNat_le.mp
  rw [Int.toNat_of_nonneg] <;>
    rw [← grid_scaled_eq h.stride_pos h.den_pos h.divides (h.series i j hc)]
  · rw [Nat.cast_mul, Nat.cast_sum, sum_mul, mul_sum]
    refine sum_le_sum fun t ht' => ?_
    rw [h.clear, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α := ℤ) (g t))
    have hsp : (0 : ℤ) ≤ 120 * (P.scale : ℤ) := by positivity
    have hx2 := mul_le_mul_of_nonneg_left hx hsp
    linarith only [hx2]
  · refine mul_nonneg (by decide) (sum_nonneg fun t ht' => ?_)
    rw [h.clear]
    exact mul_nonneg (by positivity)
      ((by positivity : (0 : ℤ) ≤ (R t : ℤ) * d).trans (ht t ht'))

def splitSum (P : ScaledPlan) (j : ℕ) (xc ic dy : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i = j then some 0 else if P.valid i j then some (P.leaf i j xc ic dy d) else none
  | i, k :: ks =>
    if i = j then some 0 else
    if P.valid i j then some (P.leaf i j xc ic dy d) else
    if i < k ∧ k < j then
      if P.valid i k then (P.splitSum j xc ic dy d k ks).map (P.leaf i k xc ic dy d + ·) else none
    else P.splitSum j xc ic dy d i ks

theorem split_sound (h : P.Sound g) (hd : 0 < d) (xc ic dy : ℤ)
    (hh : P.splitSum j xc ic dy d i ks = some c)
    (ht : ∀ t ∈ Ico i j, (R t : ℤ) * d ≤ xc * d + (↑(P.num * t / P.den) - ic) * dy) :
    (∑ t ∈ Ico i j, g t * R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i; simp
    split at hh
    · cases hh; exact leaf_sound h ‹_› hd xc ic dy ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i; simp
    split at hh
    · cases hh; exact leaf_sound h ‹_› hd xc ic dy ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [← sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd xc ic dy ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

def constantSum (P : ScaledPlan) (s t x : ℕ) : Option ℕ :=
  P.splitSum t (x : ℤ) 0 0 1 s P.breaks

theorem constant_sound (h : P.Sound g) (hh : P.constantSum s t x = some c) :
    (∑ k ∈ Ico s t, g k * x) ≤ c := by
  refine split_sound h (by decide : 0 < 1) (x : ℤ) 0 0 hh (R := fun _ => x) ?_
  intro k _
  simp

private theorem ceil_div_iff (hp : 0 < p) (hq : 0 < q) (m t : ℕ) :
    t < (q * m + p - 1) / p ↔ p * t / q < m := by
  rw [Nat.div_lt_iff_lt_mul hq, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp,
    Nat.succ_mul, Nat.mul_comm t p, Nat.mul_comm m q]
  omega

def chordSum (P : ScaledPlan) (s t i x j y : ℕ) : Option ℕ :=
  let a := min t (max s ((P.den * i + P.num - 1) / P.num))
  let d := j - i
  let dy : ℤ := (y : ℤ) - (x : ℤ)
  RowPlan.add (P.constantSum s a x) (P.splitSum t (x : ℤ) (i : ℤ) dy d a P.breaks)

theorem chord_sound (h : P.Sound g) (hs : s ≤ t) (hi : i < j) (hx : x ≤ y)
    (hh : P.chordSum s t i x j y = some c) :
    (∑ k ∈ Ico s t, g k * (x + (P.num * k / P.den - i) * (y - x) / (j - i))) ≤ c := by
  let a := min t (max s ((P.den * i + P.num - 1) / P.num))
  obtain ⟨m, n, hm, hn, rfl⟩ := RowPlan.add_some hh
  have ha : s ≤ a := le_min hs (le_max_left ..)
  have ht : a ≤ t := min_le_left ..
  rw [← sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (by omega : 0 < j - i) (x : ℤ) (i : ℤ) ((y : ℤ) - (x : ℤ)) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hlt : k < (P.den * i + P.num - 1) / P.num := by
      try dsimp only [a] at hk
      omega
    have hlt' : P.num * k / P.den < i := (ceil_div_iff h.num_pos h.den_pos i k).mp hlt
    simp [show P.num * k / P.den - i = 0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hge : (P.den * i + P.num - 1) / P.num ≤ k := by
    try dsimp only [a] at hk
    omega
  have hi' : i ≤ P.num * k / P.den :=
    not_lt.mp ((ceil_div_iff h.num_pos h.den_pos i k).not.mp (not_lt.mpr hge))
  have hb : (↑((P.num * k / P.den - i) * (y - x) / (j - i)) : ℤ) * ↑(j - i) ≤
      (↑(P.num * k / P.den - i) : ℤ) * ↑(y - x) := by
    exact_mod_cast Nat.div_mul_le_self ((P.num * k / P.den - i) * (y - x)) (j - i)
  rw [Nat.cast_sub hi', Nat.cast_sub hx] at hb
  rw [Nat.cast_add]
  linear_combination hb

def full (P : ScaledPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w + 1) x
  | ⟨j, y⟩ :: xs =>
    let r := max s (min (w + 1) ((P.den * (j + 1) + P.num - 1) / P.num))
    if i < j ∧ x ≤ y then RowPlan.add (P.chordSum s r i x j y) (P.full w r j y xs) else none

theorem full_sound (h : P.Sound g) (hs : s ≤ w + 1) (hh : P.full w s i x xs = some c) :
    (∑ t ∈ Ico s (w + 1), g t * march (P.num * t / P.den) i x xs) ≤ c := by
  induction xs generalizing s i x c with
  | nil =>
    rw [full] at hh
    simpa [march] using constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    rw [full] at hh
    split at hh
    · rename_i hij
      obtain ⟨m, n, hm, hn, rfl⟩ := RowPlan.add_some hh
      let r := max s (min (w + 1) ((P.den * (j + 1) + P.num - 1) / P.num))
      have hsr : s ≤ r := le_max_left ..
      have hrw : r ≤ w + 1 := max_le hs (min_le_left ..)
      rw [← sum_Ico_consecutive _ hsr hrw]
      refine add_le_add ?_ ?_
      · have h1 := chord_sound h hsr hij.1 hij.2 hm
        refine le_trans (le_of_eq ?_) h1
        refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have hlt : t < (P.den * (j + 1) + P.num - 1) / P.num := by
          try dsimp only [r] at ht
          omega
        have hle : P.num * t / P.den ≤ j :=
          Nat.lt_succ_iff.mp ((ceil_div_iff h.num_pos h.den_pos (j + 1) t).mp hlt)
        simp [march, hle]
      · have h2 := ih hrw hn
        refine le_trans (le_of_eq ?_) h2
        refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have hge : (P.den * (j + 1) + P.num - 1) / P.num ≤ t := by
          try dsimp only [r] at ht
          omega
        have hgt : ¬ (P.num * t / P.den ≤ j) := by
          have := (ceil_div_iff h.num_pos h.den_pos (j + 1) t).not.mp (not_lt.mpr hge)
          omega
        simp [march, hgt]
    · contradiction

end ScaledPlan

-- Monotonicity and cubic series for CardC (u = 6 and u = 7)
private theorem vol_two_mul (a w t : ℕ) :
    2 * vol a w t = (w + 1 - t) * ((t + 6 - 3 * (t % 2)) / 6) *
      (2 * a + 1 + t % 2 + (t + 6 - 3 * (t % 2)) / 6 - w) := by
  unfold vol
  dsimp only
  set r := t % 2
  set m := (t + 6 - 3 * r) / 6
  have heven : 2 ∣ (w + 1 - t) * m * (2 * a + 1 + r + m - w) := by
    by_cases htw : w + 1 ≤ t
    · rw [Nat.sub_eq_zero_of_le htw]; simp
    by_cases hwa : 2 * a + 1 + r + m ≤ w
    · rw [Nat.sub_eq_zero_of_le hwa]; simp
    have hpar : (w + 1 - t) % 2 = 0 ∨ m % 2 = 0 ∨ (2 * a + 1 + r + m - w) % 2 = 0 := by
      have : r = t % 2 := rfl
      omega
    rcases hpar with h1 | h2 | h3
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  exact Nat.mul_div_cancel' heven

def volShift2 (a w q t : ℕ) : ℤ :=
  if q ≤ t then 2 * (vol a w (t - q) : ℤ) else 0

def volInterval (w q i j : ℕ) : Bool :=
  decide (j ≤ q ∨ q + w < i ∨ (q ≤ i ∧ j ≤ q + w + 1))

theorem volShift2_series (ha : w ≤ a) (hc : volInterval w q i j = true) :
    Series (volShift2 a w q) 6 i j := by
  intro r hr
  let n := many (j - i) 6 r
  have reach (k : ℕ) (hk : k < n) : i + r + 6 * k < j := by
    have := (within (by decide : 0 < 6) hr).mp hk
    omega
  rw [volInterval, decide_eq_true_eq] at hc
  rcases hc with h | h | ⟨h1, h2⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [volShift2, show ¬ q ≤ i + r + 6 * k by omega]
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [volShift2, ite_eq_left (by omega : q ≤ i + r + 6 * k)]
    have : vol a w (i + r + 6 * k - q) = 0 := by
      unfold vol
      simp [show w + 1 - (i + r + 6 * k - q) = 0 by omega]
    simp [this]
  · let r0 : ℕ := (i + r - q) % 2
    let m0 : ℕ := (i + r - q + 6 - 3 * r0) / 6
    let A0 : ℤ := (w : ℤ) + 1 - ↑(i + r - q)
    let M0 : ℤ := (m0 : ℤ)
    let C0 : ℤ := 2 * (a : ℤ) + 1 + (r0 : ℤ) + (m0 : ℤ) - (w : ℤ)
    refine ⟨A0 * M0 * C0,
      A0 * M0 + A0 * C0 - 6 * M0 * C0,
      A0 - 6 * M0 - 6 * C0,
      -6, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [volShift2, ite_eq_left (by omega : q ≤ i + r + 6 * k)]
    have hmul : (2 : ℤ) * (vol a w (i + r + 6 * k - q) : ℤ) =
        ↑(2 * vol a w (i + r + 6 * k - q)) := by push_cast; rfl
    rw [hmul, vol_two_mul]
    have hsub : i + r + 6 * k - q = (i + r - q) + 6 * k := by omega
    have hmod : (i + r + 6 * k - q) % 2 = r0 := by
      rw [hsub]; dsimp only [r0]; omega
    have hm : (i + r + 6 * k - q + 6 - 3 * ((i + r + 6 * k - q) % 2)) / 6 = m0 + k := by
      rw [hmod, hsub]; dsimp only [m0, r0]; omega
    rw [hm, hmod]
    have hwle : i + r + 6 * k - q ≤ w + 1 := by omega
    have hcle : w ≤ 2 * a + 1 + r0 + (m0 + k) := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwle, Nat.cast_sub hcle]
    push_cast
    rw [show ((i + r + 6 * k - q : ℕ) : ℤ) = ↑(i + r - q) + 6 * (k : ℤ) by omega]
    dsimp only [A0, M0, C0]
    ring

private theorem rowC_card_mono_6 (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (hz : 2 ≤ z) (t : ℕ) :
    (Clipped.rowC (a - b) (w - 6) (z - 2) 6 t).card ≤ (Clipped.rowC a w z 0 t).card := by
  let shift : Shape → Shape := fun x => x + Finsupp.single 3 2
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Clipped.rowC, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eq] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 := by simp [shift]
    have h3 : shift x 3 = x 3 + 2 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

private theorem rowC_card_mono_7 (hb : 3 ≤ b) (hba : b ≤ a) (hw : 7 ≤ w) (hz : 2 ≤ z) (t : ℕ) :
    (Clipped.rowC (a - b) (w - 7) (z - 2) 7 t).card ≤ (Clipped.rowC a w z 0 t).card := by
  let shift : Shape → Shape := fun x => x + (Finsupp.single 2 2 + Finsupp.single 3 1)
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Clipped.rowC, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eq] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 + 2 := by simp [shift]
    have h3 : shift x 3 = x 3 + 1 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

def volumeC2 (a w z q t : ℕ) : ℤ :=
  volShift2 a w q t - volShift2 (a - (z + 1)) (w - 3 * (z + 1)) (q + 3 * (z + 1)) t

theorem volumeC2_eq (h : Clipped.Fits a w z) (q t : ℕ) :
    volumeC2 a w z q t = 2 * (volumeC a w z q t : ℤ) := by
  have hle : (if q + 3 * (z + 1) ≤ t then vol (a - (z + 1)) (w - 3 * (z + 1)) (t - (q + 3 * (z + 1))) else 0) ≤
      (if q ≤ t then vol a w (t - q) else 0) := by
    have hs := row_size h q t
    rw [← volume h.tall, ← volume h.small, ← slices, ← slices]
    omega
  unfold volumeC2 volShift2 volumeC
  rw [Nat.cast_sub hle]
  split_ifs <;> push_cast <;> ring

def planC (b u a w z : ℕ) (cuts : List ℕ) : ScaledPlan where
  eval := fun t => volumeC2 a w z 0 t - volumeC2 (a - b) (w - u) (z - 2) u t
  scale := 2
  stride := 6
  num := u
  den := 6
  valid := fun i j =>
    volInterval w 0 i j &&
    volInterval (w - 3 * (z + 1)) (3 * (z + 1)) i j &&
    volInterval (w - u) u i j &&
    volInterval (w - u - 3 * (z - 2 + 1)) (u + 3 * (z - 2 + 1)) i j
  breaks := cuts

theorem planC_sound (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a - b) (w - u) (z - 2))
    (hu : (u = 6 ∧ 2 ≤ b) ∨ (u = 7 ∧ 3 ≤ b)) (hba : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z)
    (cuts : List ℕ) :
    (planC b u a w z cuts).Sound (Clipped.incrementC a w z b u u) := by
  constructor
  · dsimp [planC]; decide
  · dsimp [planC]; decide
  · dsimp [planC]; rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · dsimp [planC]; decide
  · dsimp [planC]; exact dvd_refl 6
  · intro t
    simp only [planC, Clipped.incrementC]
    have hmono : (Clipped.rowC (a - b) (w - u) (z - 2) u t).card ≤ (Clipped.rowC a w z 0 t).card := by
      rcases hu with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact rowC_card_mono_6 hb hba hw hz t
      · exact rowC_card_mono_7 hb hba hw hz t
    rw [Nat.cast_sub hmono, volumeC2_eq ha, volumeC2_eq ht, ← vol_eqC ha, ← vol_eqC ht]
    ring
  · intro i j hv
    simp only [planC, Bool.and_eq_true, volumeC2, Nat.zero_add] at hv ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
    exact ((volShift2_series ha.tall h1).sub (volShift2_series ha.small h2)).sub
      ((volShift2_series ht.tall h3).sub (volShift2_series ht.small h4))

theorem bankC (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a - b) (w - u) (z - 2))
    (hu : (u = 6 ∧ 2 ≤ b) ∨ (u = 7 ∧ 3 ≤ b)) (hba : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z)
    (cuts : List ℕ)
    (hs : (planC b u a w z cuts).full w 0 i x xs = some c) :
    (∑ t ∈ range (w + 1), Clipped.incrementC a w z b u u t * bdr u u i x xs t) ≤ c := by
  have he := ScaledPlan.full_sound (planC_sound ha ht hu hba hw hz cuts) (Nat.zero_le _) hs
  rw [← range_eq_Ico] at he
  have hr : 6 * radius u = 6 := by
    rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  simpa only [bdr, hr, planC] using he

-- Monotonicity and cubic series for LineCardM (u = 6, q = 3, stride = 4, scale = 12)
private theorem rowLin_card_mono (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (t : ℕ) :
    (Banner.rowLin (a - b) (w - 6) 3 t).card ≤ (Banner.rowLin a w 0 t).card := by
  let shift : Shape → Shape := fun x => x + (Finsupp.single 2 1 + Finsupp.single 3 1)
  refine Finset.card_le_card_of_injOn shift ?_ ?_
  · intro x hx
    simp only [Banner.rowLin, Finset.mem_coe, Finset.mem_filter, Contact.entry] at hx ⊢
    obtain ⟨⟨hdeg, hord, hx3⟩, htail⟩ := hx
    rw [Contact.deg_eq] at hdeg ⊢
    rw [Contact.ord_eq] at hord ⊢
    rw [Banner.tail_eqLin] at htail ⊢
    have h0 : shift x 0 = x 0 := by simp [shift]
    have h1 : shift x 1 = x 1 := by simp [shift]
    have h2 : shift x 2 = x 2 + 1 := by simp [shift]
    have h3 : shift x 3 = x 3 + 1 := by simp [shift]
    rw [h0, h1, h2, h3]
    omega
  · intro x _ y _ hxy
    exact add_right_cancel hxy

def plainShift12 (a w q t : ℕ) : ℤ :=
  if q ≤ t then 12 * (LinearRows.plain a w (t - q) : ℤ) else 0

def plainInterval (w q i j : ℕ) : Bool :=
  decide (j ≤ q ∨ q + 2 * w / 3 < i ∨
    (q ≤ i ∧ j ≤ q + w / 2 + 1) ∨
    (q + w / 2 < i ∧ j ≤ q + 2 * w / 3 + 1))

theorem plainShift12_series (ha : w ≤ a) (hc : plainInterval w q i j = true) :
    Series (plainShift12 a w q) 4 i j := by
  intro r hr
  let n := many (j - i) 4 r
  have reach (k : ℕ) (hk : k < n) : i + r + 4 * k < j := by
    have := (within (by decide : 0 < 4) hr).mp hk
    omega
  rw [plainInterval, decide_eq_true_eq] at hc
  rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [plainShift12, show ¬ q ≤ i + r + 4 * k by omega]
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    have : LinearRows.plain a w (i + r + 4 * k - q) = 0 := by
      unfold LinearRows.plain
      simp [show w + (i + r + 4 * k - q) / 2 + 1 - 2 * (i + r + 4 * k - q) = 0 by omega]
    simp [this]
  · -- Branch 1: t - q ≤ w / 2, so length = (t - q)/2 + 1
    let t0 := i + r - q
    let Z0 : ℤ := (w : ℤ) + ↑(t0 / 2) - 2 * (t0 : ℤ)
    let H0 : ℤ := 2 * (a : ℤ) - 2 * ↑(t0 - t0 / 2) + 2 - Z0
    let N0 : ℤ := ↑(t0 / 2) + 1
    have hZ : ∀ k < n, ((LinearRows.rem w (i + r + 4 * k - q) : ℕ) : ℤ) = Z0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.rem, Z0, t0]
      omega
    have hH : ∀ k < n, (2 : ℤ) * ↑(a - LinearRows.cut (i + r + 4 * k - q)) + 2 -
        (LinearRows.rem w (i + r + 4 * k - q) : ℤ) = H0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      have hzk := hZ k hk
      dsimp only [LinearRows.cut, H0, t0] at hzk ⊢
      omega
    have hN : ∀ k < n, ((LinearRows.length w (i + r + 4 * k - q) : ℕ) : ℤ) = N0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.length, N0, t0]
      omega
    let P0 := 6 * N0 * (Z0 + 1) * H0 - 3 * (Z0 + 1 + H0) * N0 * (N0 - 1) + N0 * (N0 - 1) * (2 * N0 - 1)
    refine ⟨P0,
      12 * (Z0 + 1) * H0 - 36 * N0 * H0 + 12 * N0 * (Z0 + 1) +
        12 * N0 * (N0 - 1) - 6 * (Z0 + 1 + H0) * (2 * N0 - 1) +
        2 * (6 * N0 ^ 2 - 6 * N0 + 1),
      -72 * H0 + 24 * (Z0 + 1) - 72 * N0 + 24 * (2 * N0 - 1) - 12 * (Z0 + 1 + H0) +
        4 * (6 * N0 - 3),
      -144 + 48 + 16, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    rw [LinearRows.plain_eq ha, ← LinearRows.volume ha, LinearRows.slices_sum,
      LinearRows.families ha le_rfl]
    unfold LinearRows.integrated
    rw [hH k hk, hZ k hk, hN k hk]
    dsimp only [P0]
    ring
  · -- Branch 2: w / 2 < t - q ≤ 2 * w / 3, so length = w + (t - q)/2 + 1 - 2*(t - q)
    let t0 := i + r - q
    let Z0 : ℤ := (w : ℤ) + ↑(t0 / 2) - 2 * (t0 : ℤ)
    let H0 : ℤ := 2 * (a : ℤ) - 2 * ↑(t0 - t0 / 2) + 2 - Z0
    let N0 : ℤ := Z0 + 1
    have hZ : ∀ k < n, ((LinearRows.rem w (i + r + 4 * k - q) : ℕ) : ℤ) = Z0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.rem, Z0, t0]
      omega
    have hH : ∀ k < n, (2 : ℤ) * ↑(a - LinearRows.cut (i + r + 4 * k - q)) + 2 -
        (LinearRows.rem w (i + r + 4 * k - q) : ℤ) = H0 + 2 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      have hzk := hZ k hk
      dsimp only [LinearRows.cut, H0, t0] at hzk ⊢
      omega
    have hN : ∀ k < n, ((LinearRows.length w (i + r + 4 * k - q) : ℕ) : ℤ) = N0 - 6 * (k : ℤ) := by
      intro k hk
      have := reach k hk
      dsimp only [LinearRows.length, N0, Z0, t0]
      omega
    let P0 := 6 * N0 * (Z0 + 1) * H0 - 3 * (Z0 + 1 + H0) * N0 * (N0 - 1) + N0 * (N0 - 1) * (2 * N0 - 1)
    refine ⟨P0,
      -36 * (Z0 + 1) * H0 - 36 * N0 * H0 + 12 * N0 * (Z0 + 1) +
        12 * N0 * (N0 - 1) + 18 * (Z0 + 1 + H0) * (2 * N0 - 1) -
        6 * (6 * N0 ^ 2 - 6 * N0 + 1),
      216 * H0 - 72 * (Z0 + 1) - 72 * N0 - 72 * (2 * N0 - 1) - 108 * (Z0 + 1 + H0) +
        36 * (6 * N0 - 3),
      432 + 432 - 432, fun k hk => ?_⟩
    have hlt := reach k hk
    simp only [plainShift12, ite_eq_left (by omega : q ≤ i + r + 4 * k)]
    rw [LinearRows.plain_eq ha, ← LinearRows.volume ha, LinearRows.slices_sum,
      LinearRows.families ha le_rfl]
    unfold LinearRows.integrated
    rw [hH k hk, hZ k hk, hN k hk]
    dsimp only [P0]
    ring

def planM (b a w : ℕ) (cuts : List ℕ) : ScaledPlan where
  eval := fun t => plainShift12 a w 0 t - plainShift12 (a - b) (w - 6) 3 t
  scale := 12
  stride := 4
  num := 3
  den := 4
  valid := fun i j => plainInterval w 0 i j && plainInterval (w - 6) 3 i j
  breaks := cuts

theorem planM_sound (ha : w ≤ a) (ht : w - 6 ≤ a - b) (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w)
    (cuts : List ℕ) :
    (planM b a w cuts).Sound (Banner.incrementLin a w b 6 3) := by
  constructor
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; decide
  · dsimp [planM]; exact dvd_refl 4
  · intro t
    simp only [planM, Banner.incrementLin]
    have hmono := rowLin_card_mono hb hba hw t
    rw [Nat.cast_sub hmono, Banner.rowLin, Banner.rowLin]
    have h1 : ((Contact.entries a w w).filter (fun x => Banner.tailLin x + 0 = t)).card =
        LinearRows.plain a w t := by
      have := LinearRows.slices a w 0 t
      rw [Banner.rowLin] at this
      rw [this, ite_eq_left (Nat.zero_le _), Nat.sub_zero, LinearRows.volume ha, LinearRows.plain_eq ha]
    have h2 : ((Contact.entries (a - b) (w - 6) (w - 6)).filter (fun x => Banner.tailLin x + 3 = t)).card =
        if 3 ≤ t then LinearRows.plain (a - b) (w - 6) (t - 3) else 0 := by
      have := LinearRows.slices (a - b) (w - 6) 3 t
      rw [Banner.rowLin] at this
      rw [this]
      split_ifs with h3
      · rw [LinearRows.volume ht, LinearRows.plain_eq ht]
      · rfl
    rw [h1, h2]
    unfold plainShift12
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    split_ifs <;> push_cast <;> ring
  · intro i j hv
    simp only [planM, Bool.and_eq_true] at hv ⊢
    exact (plainShift12_series ha hv.1).sub (plainShift12_series ht hv.2)

theorem bankM (ha : w ≤ a) (ht : w - 6 ≤ a - b) (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w)
    (cuts : List ℕ)
    (hs : (planM b a w cuts).full (2 * w / 3) 0 i x xs = some c) :
    (∑ t ∈ range (w + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t) ≤ c := by
  have he := ScaledPlan.full_sound (planM_sound ha ht hb hba hw cuts) (Nat.zero_le _) hs
  rw [← range_eq_Ico] at he
  have hcrop : (∑ t ∈ range (w + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t) =
      ∑ t ∈ range (2 * w / 3 + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t := by
    have h1 := cropRow i x xs a w b 6
    rw [rowSeries_eq _ (by decide) (Nat.zero_le _), rowSeries_eq _ (by decide) (Nat.zero_le _),
      ← range_eq_Ico, ← range_eq_Ico] at h1
    simp_rw [LinearRows.simple_eq ha ht, ← LinearRows.count_eq ha ht] at h1
    exact h1
  rw [hcrop]
  have hbdr : ∀ t, bdr 5 9 i x xs t = march (3 * t / 4) i x xs := by
    intro t
    rw [bdr, show 6 * radius 5 = 12 by decide, show 9 * t / 12 = 3 * t / 4 by omega]
  simpa only [hbdr, planM] using he

theorem lineCardMFast (h : linearPage b 6 a w l e z i x xs = true)
    (hb : 2 ≤ b) (hba : b ≤ a) (hw : 6 ≤ w) (cuts : List ℕ)
    (hs : withinCardCost c ((planM b a w cuts).full (2 * w / 3) 0 i x xs) = true) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha, hp, hc⟩ := linearPage_basic h
  obtain ⟨c0, hc0, hcost⟩ := withinCardCost_sound hs
  refine ⟨ha, z, hp, bdr 5 9 i x xs, (bankM ha.large ha.residual hb hba hw cuts hc0).trans hcost, ?_⟩
  intro t ht
  have hk : 3 * t / 4 ≤ 6 * w / (6 * radius 6) := by rw [show 6 * radius 6 = 6 by decide]; omega
  obtain ⟨s, y, hs', hy, hO⟩ := line_march ha.positive hk hc
  rw [bdr, show 6 * radius 5 = 12 by decide, show 9 * t / 12 = 3 * t / 4 by omega]
  exact ⟨s, y, by omega, hy, hO⟩

end Aster71.Swell
end
end FastRowPlan


section BevelPlans
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
def PlanB (b u : ℕ) := ∃ a w l d c,Card b u a w l d c ∧ MapReady b u a w w w u u l d c

def PlanC (b u : ℕ) := ∃ a w z l d c,CardC b u a w z l d c ∧ MapReady b u a w z w 2 u l d c

def PlanD (b u r : ℕ) := ∃ a w z p l d c,CardD b u a w z p r l d c ∧ MapReady b u a w z p 2 r l d c

def PlanM (b u : ℕ) := ∃ a w l d c,LineCardM b u a w l d c ∧ MapReady b u a w w w u u l d c

end Aster71.Bevel
end BevelPlans
section SixLinearRowsPlan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Swell
open Finset Banner LinearRows
variable {a b q w i j l e z x c : ℕ} {xs : List Node}

def linEval (a w q t : ℕ) : ℤ :=
  if q ≤ t then
    let s := t - q
    let z := rem w s
    let n := length w s
    let h : ℤ := ↑(2 * (a - cut s) + 2) - z
    LinearRows.integrated z h n
  else 0

theorem linEval_eq (ha : w ≤ a) (q t : ℕ) :
    linEval a w q t = 12 * ((Banner.rowLin a w q t).card : ℤ) := by
  rw [linEval, LinearRows.slices]
  split
  · rw [LinearRows.slices_sum, LinearRows.families ha le_rfl]
    dsimp only; push_cast; rfl
  · simp

theorem lin_shift_order (ha : w ≤ a) (hb : 2 ≤ b) (hu : 6 ≤ w) (ht : w - 6 ≤ a - b) (t : ℕ) :
    (Banner.rowLin (a - b) (w - 6) 3 t).card ≤ (Banner.rowLin a w 0 t).card := by
  rw [LinearRows.slices, LinearRows.slices, if_pos (Nat.zero_le _), Nat.sub_zero]
  split
  · rename_i h3
    have h1 : ∀ x ∈ LinearRows.tails (w - 6) (t - 3),
        (x.1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2 + 1) ∈ LinearRows.tails w t := by
      rintro ⟨b', c', d', s'⟩ hx
      rw [LinearRows.tails_mem] at hx ⊢
      dsimp only at hx ⊢
      omega
    have h2 : ∑ x ∈ LinearRows.tails (w - 6) (t - 3), (a - b + 1 - Biv.prefixDegree x) ≤
        ∑ x ∈ LinearRows.tails (w - 6) (t - 3), (a + 1 - Biv.prefixDegree (x.1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2 + 1)) := by
      refine sum_le_sum fun ⟨b', c', d', s'⟩ hx => ?_
      change a - b + 1 - Biv.prefixDegree (b', c', d', s') ≤
        a + 1 - Biv.prefixDegree (b', c' + 1, d' + 1, s' + 1)
      unfold Biv.prefixDegree
      dsimp only
      omega
    refine h2.trans ?_
    let f : Biv.Cell → Biv.Cell := fun x => (x.1, x.2.1 + 1, x.2.2.1 + 1, x.2.2.2 + 1)
    have hinj : Set.InjOn f (LinearRows.tails (w - 6) (t - 3) : Set Biv.Cell) := by
      rintro ⟨b1, c1, d1, s1⟩ _ ⟨b2, c2, d2, s2⟩ _ heq
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hc, hd, hs⟩
      have : c1 = c2 := by omega
      have : d1 = d2 := by omega
      have : s1 = s2 := by omega
      subst_vars; rfl
    have himg : ∑ x ∈ LinearRows.tails (w - 6) (t - 3), (a + 1 - Biv.prefixDegree (f x)) =
        ∑ y ∈ (LinearRows.tails (w - 6) (t - 3)).image f, (a + 1 - Biv.prefixDegree y) :=
      (sum_image (f := fun y => a + 1 - Biv.prefixDegree y) (by
        intro x hx y hy hxy; exact hinj hx hy hxy)).symm
    change ∑ x ∈ LinearRows.tails (w - 6) (t - 3), (a + 1 - Biv.prefixDegree (f x)) ≤ _
    rw [himg]
    exact sum_le_sum_of_subset (fun y hy => by
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩; exact h1 x hx)
  · exact Nat.zero_le _

def linSlice (w q i j : ℕ) : Bool :=
  Nat.ble j q ||
  (Nat.ble q i && Nat.ble (2 * (j - 1 - q)) w) ||
  (Nat.ble q i && Nat.ble (w + 1) (2 * (i - q)) && Nat.ble (3 * (j - 1 - q)) (2 * w)) ||
  Nat.ble (q + 2 * w / 3 + 1) i

private theorem LinearOn.integrate_lin {n : ℕ} {f g t : ℕ → ℕ}
    (hf : LinearOn n f) (hg : LinearOn n g) (ht : LinearOn n t) :
    Cubic n (fun k => LinearRows.integrated (f k) (g k) (t k)) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  obtain ⟨e, x, ht⟩ := ht
  let A := 4 + 3*a + 6*a*c + 9*c - 6*e - 3*e*a - 3*e*c + 2*e^2
  let B := 3*b + 6*(a*d + b*c) + 9*d - 6*x - 3*(e*b + x*a) - 3*(e*d + x*c) + 4*e*x
  let C := 6*b*d - 3*x*b - 3*x*d + 2*x^2
  refine ⟨e*A, x*A + e*B, x*B + e*C, x*C, fun k hk => ?_⟩
  dsimp only [LinearRows.integrated, A, B, C]
  rw [hf k hk, hg k hk, ht k hk]
  ring

theorem linEval_series (ha : w ≤ a) (hc : linSlice w q i j = true) :
    Series (linEval a w q) 2 i j := by
  intro r hr
  have reach (k : ℕ) (hk : k < many (j - i) 2 r) : i + r + 2 * k < j := by
    have := (within (by decide : 0 < 2) hr).mp hk
    omega
  simp only [linSlice, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hc
  rcases hc with ((hj | ⟨hi, hlo⟩) | ⟨⟨hi, hmid⟩, hhi⟩) | htop
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [linEval, show ¬ q ≤ i + r + 2 * k by omega]
  · let s0 := i + r - q
    have hrem : LinearOn (many (j - i) 2 r) (fun k => rem w (i + r + 2 * k - q)) := by
      refine ⟨↑(w + s0 / 2) - 2 * ↑s0, -3, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [rem]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hlen : LinearOn (many (j - i) 2 r) (fun k => length w (i + r + 2 * k - q)) := by
      refine ⟨↑(s0 / 2 + 1), 1, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [length]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hht : LinearOn (many (j - i) 2 r) (fun k => 2 * (a - cut (i + r + 2 * k - q)) + 2 - rem w (i + r + 2 * k - q)) := by
      refine ⟨↑(2 * (a - (s0 - s0 / 2)) + 2) - ↑(w + s0 / 2 - 2 * s0), 1, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [rem, cut]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hcub := LinearOn.integrate_lin hrem hht hlen
    rcases hcub with ⟨c0, c1, c2, c3, hpoly⟩
    refine ⟨c0, c1, c2, c3, fun k hk => ?_⟩
    have ht := reach k hk
    have hqt : q ≤ i + r + 2 * k := by omega
    have hle : rem w (i + r + 2 * k - q) ≤ 2 * (a - cut (i + r + 2 * k - q)) + 2 := by
      unfold rem cut; omega
    simp only [linEval, if_pos hqt]
    rw [← Nat.cast_sub hle]
    exact hpoly k hk
  · let s0 := i + r - q
    have hrem : LinearOn (many (j - i) 2 r) (fun k => rem w (i + r + 2 * k - q)) := by
      refine ⟨↑(w + s0 / 2) - 2 * ↑s0, -3, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [rem]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hlen : LinearOn (many (j - i) 2 r) (fun k => length w (i + r + 2 * k - q)) := by
      refine ⟨↑(w + s0 / 2 + 1) - 2 * ↑s0, -3, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [length]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hht : LinearOn (many (j - i) 2 r) (fun k => 2 * (a - cut (i + r + 2 * k - q)) + 2 - rem w (i + r + 2 * k - q)) := by
      refine ⟨↑(2 * (a - (s0 - s0 / 2)) + 2) - ↑(w + s0 / 2 - 2 * s0), 1, fun k hk => ?_⟩
      have := reach k hk
      dsimp only [rem, cut]
      have hs : i + r + 2 * k - q = s0 + 2 * k := by omega
      have hdiv : (s0 + 2 * k) / 2 = s0 / 2 + k := by omega
      rw [hs, hdiv]; omega
    have hcub := LinearOn.integrate_lin hrem hht hlen
    rcases hcub with ⟨c0, c1, c2, c3, hpoly⟩
    refine ⟨c0, c1, c2, c3, fun k hk => ?_⟩
    have ht := reach k hk
    have hqt : q ≤ i + r + 2 * k := by omega
    have hle : rem w (i + r + 2 * k - q) ≤ 2 * (a - cut (i + r + 2 * k - q)) + 2 := by
      unfold rem cut; omega
    simp only [linEval, if_pos hqt]
    rw [← Nat.cast_sub hle]
    exact hpoly k hk
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    have hqt : q ≤ i + r + 2 * k := by omega
    have hlen0 : length w (i + r + 2 * k - q) = 0 := by unfold length; omega
    simp [linEval, hqt, hlen0, LinearRows.integrated]

def linearPlan (a w b : ℕ) : RowPlan where
  eval := fun t => linEval a w 0 t - linEval (a - b) (w - 6) 3 t
  stride := 2
  valid := fun i j => linSlice w 0 i j && linSlice (w - 6) 3 i j
  breaks := [3, w / 2 + 1, (w - 6) / 2 + 4, 2 * (w - 6) / 3 + 4, 2 * w / 3 + 1]

theorem linearPlan_sound (ha : w ≤ a) (ht : w - 6 ≤ a - b) (hb : 2 ≤ b) (hu : 6 ≤ w) :
    (linearPlan a w b).Sound (fun t => 2 * Banner.incrementLin a w b 6 3 t) := by
  refine ⟨show 0 < 2 by decide, ?_, ?_⟩
  · intro t
    simp only [linearPlan, linEval_eq ha, linEval_eq ht, Banner.incrementLin,
      Nat.cast_sub (lin_shift_order ha hb hu ht t), Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro i j hh
    simp only [linearPlan, Bool.and_eq_true] at hh ⊢
    exact (linEval_series ha hh.1).sub (linEval_series ht hh.2)

def lineCheck (a w b i x c : ℕ) (xs : List Node) : Bool :=
  match (linearPlan a w b).scaled (2 * w / 3) 5 9 0 i x xs with
  | none => false
  | some v => Nat.ble v (2 * c)

theorem lineCardM_plan (h : linearPage b 6 a w l e z i x xs = true)
    (hb : 2 ≤ b) (hu : 6 ≤ w) (hs : lineCheck a w b i x c xs = true) :
    LineCardM b 6 a w l e c := by
  obtain ⟨ha, hp, hc⟩ := linearPage_basic h
  unfold lineCheck at hs
  split at hs
  · contradiction
  rename_i v hv
  have hvc : v ≤ 2 * c := Nat.ble_eq.mp hs
  have hsum := RowPlan.scaled_sound (linearPlan_sound ha.large ha.residual hb hu) (Nat.zero_le _) (by decide) hv
  have hsum2 : 2 * ∑ t ∈ Ico 0 (2 * w / 3 + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t ≤ v := by
    rw [mul_sum]
    simpa only [mul_assoc] using hsum
  have hle : ∑ t ∈ Ico 0 (2 * w / 3 + 1), Banner.incrementLin a w b 6 3 t * bdr 5 9 i x xs t ≤ c := by omega
  refine lineCardM h ?_
  rw [LinearRows.simple_eq ha.large ha.residual, rowSeries_eq _ (by decide) (Nat.zero_le _)]
  simpa only [LinearRows.count_eq ha.large ha.residual] using hle

end Aster71.Swell
end
end SixLinearRowsPlan
