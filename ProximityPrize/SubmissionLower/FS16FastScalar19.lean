import ProximityPrize.SubmissionLower.FS16FastScalar18
set_option Elab.async false

/- BevelRow -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelRow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)




/-- On the upper corner, either the third derivative capacity or the remaining
ordinary degree determines the last usable row. -/
def edge (s e : ℕ) := min (3*s) (2*s+e)

theorem edge_bound {A B C D T U P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T ≤ A) (hT : T ≤ s)
    (hw : U+s+2*J ≤ W)
    (hp : U+s+4*J ≤ 4*P)
    (hz : U+s+2*J ≤ 2*(Z₀+P))
    (h₁ : U ≤ 3*T) (h₂ : U ≤ 2*T+(Z₀-D)) :
    U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
  have he : U ≤ 2*T+(P-(C+D)) := by omega
  have hf : 2*(U-T) ≤ U+s := by omega
  have h₃ : U ≤ T+(P-(C+D))+min (Z₀-D) (P-(C+D)) := by omega
  have h₄ : U ≤ s+B := by omega
  have h₅ : 4*U ≤ 6*s+3*B := by omega
  have h₆ : 3*U ≤ 4*s+2*B := by omega
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
  all_goals omega

theorem edge_exact {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : m ≤ W ∧ (0 < m → m+s+2*J ≤ W))
    (hp : 0 < m → m+s+4*J ≤ 4*P)
    (hz : 0 < m → m+s+2*J ≤ 2*(Z₀+P)) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ : U ≤ 2*T+(Z₀-D) := (min_le_right ..).trans (min_le_right ..)
  have h₄ := edge_bound (U:=U) (A:=A) (P:=P) (Z₀:=Z₀) hJ hS
    (le_trans hA.le (min_le_left ..)) (le_trans hA.le (min_le_right ..))
    (by have := hw.2 he;omega) (by have := hp he;omega) (by have := hz he;omega) h₂ h₃
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

end FS16Aster71.Bevel
end
end
end BevelRow

section BevelPoint
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ : ℕ}

def paid (a w z p Y₀ m : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p (a+w-Y₀) then charge w z p (a+w-Y₀) m x else 0

theorem gain_tall (ha : s ≤ a) :
    Tickets.pairedGain a b c s e f = Tickets.pairedGain s b c s e f := by
  unfold Tickets.pairedGain Tickets.gain
  dsimp only
  have he : Tickets.limit b c s (min e f) ≤ min (3*s) (2*s+min e f) :=
    le_trans (min_le_left ..) (min_le_left ..)
  generalize Tickets.limit b c s (min e f) = t at *
  rw [min_eq_right (show t ≤ min (3*a) (2*a+min e f) by omega),min_eq_right he,
    min_eq_right (show s+f+min e f ≤ a+f+min e f by omega),min_self]

theorem off_board (h : Fit a w z p Y₀) (hx : x ∈ Hinge.pool a w z p)
    (hn : x ∉ (board w Y₀).image (display a w)) :
    Hinge.charge w z p m x = paid a w z p Y₀ m x := by
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  have ht : x ∈ tiles a w z p (a+w-Y₀) := by
    rw [tiles,mem_filter,slope_eq]
    exact ⟨hx,by omega⟩
  by_cases ho : offset (a+w-Y₀) x.degree = 0
  · simp only [paid,if_pos ht,charge,Hinge.charge,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset (a+w-Y₀) x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [paid,if_pos ht,Hinge.charge,charge]
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved]
  rw [gain_tall (show v ≤ x 0 by omega),gain_tall hv]
  generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega

def ridge (e s : ℕ) := s+edge s e
def height (a w i j m : ℕ) := m+w+i-(a+j)

theorem on_row (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.first
  have h₁ := h.second
  have h₂ := h.last
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_exact (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) (by omega) (by omega)]
  unfold height
  omega

theorem release_eq (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

end FS16Aster71.Bevel
end
end
end BevelPoint
end

/- BevelCount -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelCount
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





def ceil4 (x : ℕ) := (x+3)/4
def delta34 (x : ℕ) := (x+2)/3-(x+3)/4
def level (e s : ℕ) := s+min (3*s) (2*s+e)
def rowGain (e h q : ℕ) :=
  ∑ r ∈ range q,(ceil4 (h-r)+delta34 (h-r-4*e))

theorem less_level (e s h : ℕ) :
    level e s < h ↔ s < ceil4 h + delta34 (h-4*e) := by
  unfold level ceil4 delta34
  omega

theorem below_count (hn : h ≤ n) (e : ℕ) :
    (∑ s ∈ range n, if level e s < h then 1 else 0) =
      ceil4 h + delta34 (h-4*e) := by
  have he : (range n).filter (fun s => level e s < h) =
      range (ceil4 h + delta34 (h-4*e)) := by
    ext s
    rw [mem_filter,mem_range,mem_range,←less_level]
    unfold level
    omega
  rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

def spent (e q h s : ℕ) := if q ≤ s then h-(q+level e (s-q)) else 0

theorem shifted (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,spent e q h s) = ∑ s ∈ range n,(h-q-level e s) := by
  conv_lhs => rw [show n=q+(n-q) by omega,sum_range_add]
  have hz : (∑ s ∈ range q,spent e q h s)=0 := by
    refine sum_eq_zero fun s hs => ?_
    rw [spent,if_neg (not_le.mpr (mem_range.mp hs))]
  rw [hz,zero_add]
  trans ∑ s ∈ range (n-q),(h-q-level e s)
  · refine sum_congr rfl fun s _ => ?_
    rw [spent,if_pos (by omega),show q+s-q=s by omega,Nat.sub_sub]
  refine sum_subset (range_mono (Nat.sub_le n q)) fun s hs ht => ?_
  rw [mem_range] at ht
  unfold level
  omega

theorem row_split (hn : h ≤ n) (hq : q ≤ n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have hh (s : ℕ) : h-level e s = h-q-level e s +
      ∑ r ∈ range q,if level e s < h-r then 1 else 0 := by
    have he : (range q).filter (fun r => level e s < h-r) = range (min q (h-level e s)) := by
      ext r
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
    omega
  rw [shifted hn hq]
  refine (sum_congr rfl (fun s _ => hh s)).trans ?_
  rw [sum_add_distrib,sum_comm (s:=range n) (t:=range q)]
  congr 1
  refine sum_congr rfl fun r _ => below_count (by omega) e

end FS16Aster71.Bevel
end
end
end BevelCount

section BevelDrop
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ : ℕ}

def savings (a w z Y₀ m : ℕ) :=
  ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i), ∑ d ∈ range (j/2+1),
    rowGain (z-d) (height a w i j m) (Y₀-i-j)

theorem point_sum (h : Fits a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.first
  have hw := h.narrow
  have he := row_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (by omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Fits a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Fits a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end FS16Aster71.Bevel
end
end
end BevelDrop
end

/- BevelDelta -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ Y₁ X₀ X₁ : ℕ}

def baseLine (a w Y₀ m : ℕ) := ∑ i ∈ range Y₀, ∑ j ∈ range (Y₀-i),
  (j/2+1) * ∑ r ∈ range (Y₀-i-j), ceil4 (height a w i j m-r)

def pocket (Y₀ : ℕ) : Finset Quad := (range Y₀).sigma fun i =>
  (range (Y₀-i)).sigma fun j => (range (j/2+1)).sigma fun _ => range (Y₀-i-j)
def corner (a w z m : ℕ) (v : Quad) :=
  height a w v.1 v.2.1 m - v.2.2.2 - 4*(z-v.2.2.1)
def surplus (a w z Y₀ m : ℕ) :=
  ∑ v ∈ pocket Y₀,delta34 (corner a w z m v)

theorem split_gain (a w z Y₀ m : ℕ) :
    savings a w z Y₀ m = baseLine a w Y₀ m + surplus a w z Y₀ m := by
  unfold savings baseLine surplus rowGain pocket
  simp only [sum_sigma,corner,sum_add_distrib,sum_const,card_range,smul_eq_mul]

theorem mem_pocket : ⟨i,j,d,r⟩ ∈ pocket Y₀ ↔
    i < Y₀ ∧ j < Y₀-i ∧ d < j/2+1 ∧ r < Y₀-i-j := by
  simp only [pocket,mem_sigma,mem_range]

theorem pocket_mono (h : Y₀ ≤ Y₁) : pocket Y₀ ⊆ pocket Y₁ := by
  rintro ⟨i,j,d,r⟩ hv
  rw [mem_pocket] at hv ⊢
  omega

def triangle (n : ℕ) := (range n).sigma fun i => range (n-i)
theorem triangle_card (n : ℕ) : (triangle n).card = n*(n+1)/2 := by
  have he (n : ℕ) : 2*(∑ i ∈ range n,(n-i)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : ∑ i ∈ range n,(n+1-i) = ∑ i ∈ range n,(n-i+1) :=
        sum_congr rfl fun i hi => by have := mem_range.mp hi;omega
      rw [sum_range_succ,hh,sum_add_distrib,sum_const,card_range,smul_eq_mul]
      rw [show n+1-n=1 by omega]
      linarith only [ih]
  simp only [triangle,card_sigma,card_range]
  have := he n
  omega

def activeCorner (a w z Y₀ m : ℕ) :=
  (pocket Y₀).filter fun v => 0 < corner a w z m v

def stamp (Y₀ : ℕ) (v : Quad) : (Σ _ : ℕ, ℕ) × ℕ × ℕ :=
  (⟨v.2.1-2*v.2.2.1,v.2.2.2⟩,Y₀-v.1-v.2.1,v.2.2.1)

theorem stamp_inj (Y₀ : ℕ) : Set.InjOn (stamp Y₀) (↑(pocket Y₀)) := by
  rintro ⟨i,j,d,r⟩ h₁ ⟨i',j',d',r'⟩ h₂ he
  have hs := mem_pocket.mp h₁
  have ht := mem_pocket.mp h₂
  have hd := congrArg (fun z => z.2.2) he
  have hj := congrArg (fun z => z.1.1) he
  have hi := congrArg (fun z => z.2.1) he
  have hr := congrArg (fun z => z.1.2) he
  simp only [stamp] at hd hj hi hr
  rw [show i=i' by omega,show j=j' by omega,show d=d' by omega,show r=r' by omega]

theorem active_bound (hZ : m+w+Y₀ ≤ a+4*z+X₀) :
    (activeCorner a w z Y₀ m).card ≤
      ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1)) := by
  have hh : (activeCorner a w z Y₀ m).image (stamp Y₀) ⊆
      triangle (X₀/2+1) ×ˢ (range (X₀+1) ×ˢ range (Y₀/2+1)) := by
    intro x hx
    obtain ⟨⟨i,j,d,r⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hg,he⟩ := mem_filter.mp hv
    have ht := mem_pocket.mp hg
    simp only [corner,height] at he
    simp only [stamp,mem_product,triangle,mem_sigma,mem_range]
    omega
  have h₁ := card_le_card hh
  rw [card_image_of_injOn ((stamp_inj Y₀).mono (show (↑(activeCorner a w z Y₀ m) : Set Quad)
    ⊆ ↑(pocket Y₀) from fun v hv => (mem_filter.mp hv).1)),card_product,card_product,
    card_range,card_range,triangle_card] at h₁
  exact h₁

end FS16Aster71.Bevel
end
end
end

/- BevelLine -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelLine
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ Y₁ X₀ X₁ : ℕ}


def weightRow (n : ℕ) := (n/2+1)*((n+1)/2+1)
def pen (n : ℕ) := (n/4+1)*(n-2*(n/4))

theorem sum_weightRow (n : ℕ) : ∑ j ∈ range (n+1),(j/2+1) = weightRow n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,weightRow,weightRow]
    rw [show (n+1+1)/2=n/2+1 by omega]
    ring

theorem pen_next (n : ℕ) : pen (n+1) = pen n + ceil4 (n+1) := by
  unfold pen ceil4
  rw [show (n+1+3)/4=n/4+1 by omega]
  by_cases he : (n+1)/4 = n/4
  · rw [he,show n+1-2*(n/4)=n-2*(n/4)+1 by omega]
    ring
  rw [show (n+1)/4=n/4+1 by omega,show n+1-2*(n/4+1)=2*(n/4)+2 by omega,
    show n-2*(n/4)=2*(n/4)+3 by omega]
  ring

theorem add_pen (m a n : ℕ) :
    (∑ i ∈ range n,ceil4 (m+i-a)) + pen (m-(a+1)) = pen (m+n-(a+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_right_comm,ih]
    by_cases h : m+n≤a
    · rw [show m+n-(a+1)=0 by omega,show m+n-a=0 by omega,show m+(n+1)-(a+1)=0 by omega]
      decide
    rw [show m+(n+1)-(a+1)=(m+n-(a+1))+1 by omega,pen_next,
      show m+n-(a+1)+1=m+n-a by omega]

theorem collapse (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n,(j/2+1)*∑ r ∈ range (n-j),f (j+r)) =
      ∑ k ∈ range n,weightRow k*f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (j : ℕ) (hj : j ∈ range n) :
        (j/2+1)*∑ r ∈ range (n+1-j),f (j+r) =
        (j/2+1)*∑ r ∈ range (n-j),f (j+r) + (j/2+1)*f n := by
      have := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,sum_range_succ,show j+(n-j)=n by omega,mul_add]
    rw [sum_range_succ,sum_range_succ,sum_congr rfl he,sum_add_distrib,ih,
      ←sum_mul,show n+1-n=1 by omega,sum_range_one,add_zero,add_assoc,
      ←add_mul,←sum_range_succ (f:=fun j => j/2+1),sum_weightRow]

theorem swap_tri (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n,∑ j ∈ range (n-i),f i j) =
      ∑ j ∈ range n,∑ i ∈ range (n-j),f i j := by
  have he (i : ℕ) : (range n).filter (fun j => i+j<n) = range (n-i) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  trans ∑ i ∈ range n,∑ j ∈ range n,if i+j<n then f i j else 0
  · refine sum_congr rfl fun i _ => ?_
    rw [←sum_filter,he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [add_comm _ j]
  rw [←sum_filter,he]

def spanCharge (Y₀ v x : ℕ) := ∑ j ∈ range Y₀,weightRow j*pen (x-v*j)

theorem line_eq (a w Y₀ m : ℕ) :
    baseLine a w Y₀ m + spanCharge Y₀ 1 (m+w-(a+1)) =
      spanCharge Y₀ 2 (m+w+Y₀-(a+1)) := by
  let f := fun i k => ceil4 (m+w+i-(a+k))
  have hx (i : ℕ) : (∑ j ∈ range (Y₀-i),(j/2+1)*
      ∑ r ∈ range (Y₀-i-j),ceil4 (height a w i j m-r)) =
      ∑ k ∈ range (Y₀-i),weightRow k*f i k := by
    rw [←collapse]
    refine sum_congr rfl fun j _ => congrArg ((j/2+1)*·) (sum_congr rfl fun r _ => ?_)
    unfold f height
    rw [Nat.sub_sub,add_assoc a]
  unfold baseLine spanCharge
  rw [sum_congr rfl (fun i _ => hx i),swap_tri (fun i k => weightRow k*f i k),←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have he := mem_range.mp hk
  rw [←mul_sum,←mul_add]
  refine congrArg (weightRow k*·) ?_
  dsimp only [f]
  rw [show m+w-(a+1)-1*k=m+w-(a+k+1) by omega, add_pen,
    show m+w+(Y₀-k)-(a+k+1)=m+w+Y₀-(a+1)-2*k by omega]

end FS16Aster71.Bevel
end
end
end BevelLine

section BevelLoss
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}
def sumRows (a w Y₀ : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ k ∈ range Y₀, weightRow k * ∑ i ∈ range (Y₀-k), f (a-i) (w-k)

def missed (f : ℕ → ℕ → ℕ) (a w z p Y₀ : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p (a+w-Y₀) then 0 else f x.degree (x 1+x 2+x 3)

theorem missed_sum (h : Fit a w z p Y₀) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (f : ℕ → ℕ → ℕ) :
    (∑ s ∈ range (w+d-2*j+1), missed f a w z p Y₀ (point a w i j d s)) =
      ∑ s ∈ range (Y₀-i-j),f (a-i) (w-(j+s)) := by
  have := h.narrow
  rw [← sum_subset (range_mono (show Y₀-i-j ≤ w+d-2*j+1 by omega))
    (f:=fun s => missed f a w z p Y₀ (point a w i j d s)) (by
      intro s hs hn
      rw [mem_range] at hn hs
      rw [missed,if_pos ((kept_iff h hi hj hd hs).mpr (by omega))])]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have hx : s < w+d-2*j+1 := by omega
  obtain ⟨hn,_,hg⟩ := info h hi hj hd hx
  rw [missed,if_neg (mt (kept_iff h hi hj hd hx).mp (not_le.mpr hs)),hn,hg,
    show w-s-j=w-(j+s) by omega]

theorem missed_board (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ (board w Y₀).image (display a w), missed f a w z p Y₀ x) =
      sumRows a w Y₀ f := by
  rw [sum_image (display_inj h)]
  unfold board sumRows
  simp only [sum_sigma,display,mul_sum]
  rw [swap_tri (fun k i => weightRow k*f (a-i) (w-k))]
  refine sum_congr rfl fun i hi => ?_
  rw [←collapse (fun k => f (a-i) (w-k))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl (fun d hd => missed_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) f)]
  simp [sum_const]

theorem loss_eq (h : Fit a w z p Y₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3)) + sumRows a w Y₀ f := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := filter_subset _ _
  have hm : ∑ x ∈ Hinge.pool a w z p,missed f a w z p Y₀ x =
      ∑ x ∈ Hinge.pool a w z p \ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3) := by
    rw [←sum_sdiff hs (f:=missed f a w z p Y₀),sum_eq_zero (s:=tiles a w z p (a+w-Y₀))
      (f:=missed f a w z p Y₀) (fun x hx => by rw [missed,if_pos hx]),add_zero]
    exact sum_congr rfl fun x hx => by rw [missed,if_neg (mem_sdiff.mp hx).2]
  rw [←sum_sdiff hs,←hm,add_comm,←missed_board h]
  congr 1
  symm
  apply sum_subset (board_inside h)
  intro x hx hn
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  rw [missed,if_pos (show x ∈ tiles a w z p (a+w-Y₀) from by
    rw [tiles,mem_filter,slope_eq];exact ⟨hx,by omega⟩)]

end FS16Aster71.Bevel
end
end
end BevelLoss
end

/- BevelPower -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





theorem twos (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (∑ k ∈ range ((n+1)/2),f (2*k)) + ∑ k ∈ range (n/2),f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨j,h⟩ := h
      rw [show (n+1)/2=j by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
        sum_range_succ,show 2*j=n by omega,add_right_comm]
    obtain ⟨j,h⟩ := h
    rw [show (n+1)/2=j+1 by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
      sum_range_succ (f:=fun k => f (2*k+1)),show 2*j+1=n by omega,add_assoc]

def chunk (f : ℕ → ℕ) (n r : ℕ) :=
  ∑ k ∈ range ((n+3-r)/4),f (4*k+r)

theorem fours (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (chunk f n 0 + chunk f n 2) + (chunk f n 1 + chunk f n 3) := by
  rw [twos f n,twos (fun k => f (2*k)),twos (fun k => f (2*k+1))]
  simp only [chunk,show ((n+1)/2+1)/2=(n+3-0)/4 by omega,
    show ((n+1)/2)/2=(n+3-2)/4 by omega,show (n/2+1)/2=(n+3-1)/4 by omega,
    show n/2/2=(n+3-3)/4 by omega]
  simp only [show ∀ j : ℕ,2*(2*j)=4*j by intro j;omega,
    show ∀ j : ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]

/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def quadraticSum (a b c d e f n : ℤ) :=
  60*n*a*d + 30*n*(n-1)*(a*e+b*d) +
  10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
  15*n^2*(n-1)^2*(b*f+c*e) +
  2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f

theorem quadratic_sum (a b c d e f : ℤ) (n : ℕ) :
    60*(∑ k ∈ range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
      quadraticSum a b c d e f n := by
  induction n with
  | zero => simp [quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quadraticSum
    ring

end FS16Aster71.Bevel
end
end
end

/- BevelSpan -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


theorem chunk_zero {f : ℕ → ℕ} (n l : ℕ) (he : ∀ k, l ≤ k → f k = 0) :
    (∑ k ∈ range n,f k) = ∑ k ∈ range (min n l), f k := by
  symm
  apply sum_subset (range_mono (min_le_left ..))
  intro i hi h
  rw [mem_range] at hi h
  exact he i (by omega)

theorem pen_poly {k₀ : ℕ} (h : v*k₀ ≤ t/4) :
    (pen (t-4*(v*k₀)):ℤ) = ((t/4:ℕ)+1 : ℤ)*↑(t-2*(t/4)) +
      (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1 : ℤ)))*(k₀:ℤ) + (2*(v:ℤ)^2)*(k₀:ℤ)^2 := by
  unfold pen
  rw [show (t-4*(v*k₀))/4=t/4-v*k₀ by omega]
  have hq : 2*(v*k₀) ≤ t-2*(t/4) := by omega
  rw [show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem weight_poly (r k₀ : ℕ) :
    (weightRow (4*k₀+r):ℤ) =
      ↑(r/2+1)*↑((r+1)/2+1) + (2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ) + 4*(k₀:ℤ)^2 := by
  unfold weightRow
  rw [show (4*k₀+r)/2=2*k₀+r/2 by omega,show (4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
  push_cast
  ring

def polyRow (n v x r : ℕ) :=
  let t := x-v*r
  let q : ℤ := ↑(t/4)
  let a : ℤ := ↑(r/2+1)
  let b : ℤ := ↑((r+1)/2+1)
  let d : ℤ := ↑(t-2*(t/4))
  quadraticSum (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
    (↑(min ((n+3-r)/4) (t/4/v+1)))

theorem chunk_exact (hv : 0<v) (n x r : ℕ) :
    60*(chunk (fun j => weightRow j*pen (x-v*j)) n r:ℤ) = polyRow n v x r := by
  let t := x-v*r
  have step (i : ℕ) : x-v*(4*i+r)=t-4*(v*i) := by
    unfold t
    rw [Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
  unfold chunk
  rw [chunk_zero _ (t/4/v+1)]
  · unfold polyRow
    dsimp only
    rw [←quadratic_sum,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : i*v ≤ t/4 := (Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
    rw [mul_comm] at ht
    rw [Nat.cast_mul,weight_poly,step,pen_poly ht]
  · intro i hi
    have ht : t/4 < i*v := (Nat.div_lt_iff_lt_mul hv).mp (by omega)
    rw [mul_comm] at ht
    dsimp only
    rw [step,show t-4*(v*i)=0 by omega]
    simp [pen]

/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
def rowNumerator (a b c d e f n : ℕ) : ℕ :=
  let s := n*(n-1)
  let p := s*(2*n-1)
  let g := 15*s*s
  60*n*a*d + 30*s*b*d + 10*p*(a*f+c*d) + g*b*f + 2*p*(3*s-1)*c*f
    - e*(30*s*a + 10*p*b + g*c)

theorem rowNumerator_eq (a b c d e f n : ℕ) :
    rowNumerator a b c d e f n =
    (quadraticSum a b c d (-(e:ℤ)) f n).toNat := by
  have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
  unfold rowNumerator
  dsimp only
  rw [sub]
  congr 1
  unfold quadraticSum
  match n with
  | 0 => simp
  | 1 => push_cast; ring
  | n+2 =>
    have hp : 1≤3*((n+2)*(n+2-1)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
      Nat.cast_sub (show 1≤n+2 by omega)]
    push_cast
    ring

def ticketRow (n v x r : ℕ) :=
  let t := x-v*r
  let q := t/4
  let a := r/2+1
  let b := (r+1)/2+1
  let d := t-2*q
  rowNumerator (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
    (min ((n+3-r)/4) (q/v+1))

theorem ticketRow_eq (n v x r : ℕ) : ticketRow n v x r = (polyRow n v x r).toNat := by
  unfold ticketRow polyRow
  dsimp only
  rw [rowNumerator_eq]
  push_cast
  rw [neg_mul]

def fastSpan (n v x : ℕ) :=
  ((ticketRow n v x 0 + ticketRow n v x 2) + (ticketRow n v x 1 + ticketRow n v x 3)) / 60

theorem fastSpan_eq (hv : 0<v) (n x : ℕ) : fastSpan n v x = spanCharge n v x := by
  unfold fastSpan spanCharge
  simp only [ticketRow_eq,←chunk_exact hv]
  rw [fours]
  omega

-- [ag1 esp_fastline_nat: fastLine]
private theorem fl_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem fl_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem fl_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem fl_div (a b : ℕ) : Nat.div a b = a / b := rfl

private def flRowNum (a b c d e f n : ℕ) : ℕ :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  let t1 := Nat.mul (Nat.mul (Nat.mul 60 n) a) d
  let t2 := Nat.mul (Nat.mul (Nat.mul 30 s) b) d
  let t3 := Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))
  let t4 := Nat.mul (Nat.mul g b) f
  let t5 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f
  let pos := Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5
  let neg := Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c))
  Nat.sub pos neg

private theorem flRowNum_eq (a b c d e f n : ℕ) :
    flRowNum a b c d e f n = rowNumerator a b c d e f n := rfl

private def flTicketRow (n v f2 a b x r : ℕ) : ℕ :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  let m1 := Nat.div (Nat.sub (Nat.add n 3) r) 4
  let m2 := Nat.add (Nat.div q v) 1
  let k := match Nat.ble m1 m2 with | true => m1 | false => m2
  flRowNum a b 4 (Nat.mul q1 d) (Nat.mul v (Nat.add d (Nat.mul 2 q1))) f2 k

private theorem flTicketRow_eq (n v x r : ℕ) :
    flTicketRow n v (2 * v ^ 2) ((r / 2 + 1) * ((r + 1) / 2 + 1)) (2 * (r / 2 + 1 + ((r + 1) / 2 + 1))) x r =
    ticketRow n v x r := by
  unfold flTicketRow ticketRow
  dsimp only
  rw [flRowNum_eq]
  simp only [fl_add, fl_mul, fl_sub, fl_div]
  congr 1
  cases hq : Nat.ble ((n + 3 - r) / 4) ((x - v * r) / 4 / v + 1)
  · have hlt : ¬ (n + 3 - r) / 4 ≤ (x - v * r) / 4 / v + 1 := fun h => by
      rw [Nat.ble_eq.mpr h] at hq; exact Bool.false_ne_true hq.symm
    exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp hq)).symm

private def flSpan (n v f2 x : ℕ) : ℕ :=
  Nat.div
    (Nat.add
      (Nat.add (flTicketRow n v f2 1 4 x 0) (flTicketRow n v f2 4 8 x 2))
      (Nat.add (flTicketRow n v f2 2 6 x 1) (flTicketRow n v f2 6 10 x 3)))
    60

private theorem flSpan_eq2 (n x : ℕ) : flSpan n 2 8 x = fastSpan n 2 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 2 x 0, ← flTicketRow_eq n 2 x 1, ← flTicketRow_eq n 2 x 2, ← flTicketRow_eq n 2 x 3]
  rfl

private theorem flSpan_eq1 (n x : ℕ) : flSpan n 1 2 x = fastSpan n 1 x := by
  unfold flSpan fastSpan
  simp only [fl_add, fl_div]
  rw [← flTicketRow_eq n 1 x 0, ← flTicketRow_eq n 1 x 1, ← flTicketRow_eq n 1 x 2, ← flTicketRow_eq n 1 x 3]
  rfl

def fastLine (a w y m : ℕ) :=
  let base := Nat.add m w
  let a1 := Nat.add a 1
  Nat.sub (flSpan y 2 8 (Nat.sub (Nat.add base y) a1)) (flSpan y 1 2 (Nat.sub base a1))

theorem fastLine_eq (a w y m : ℕ) : fastLine a w y m = baseLine a w y m := by
  unfold fastLine
  dsimp only
  simp only [fl_add, fl_sub, flSpan_eq2, flSpan_eq1]
  rw [fastSpan_eq (by decide : 0<2), fastSpan_eq (by decide : 0<1), ← line_eq,
    Nat.add_sub_cancel]

end FS16Aster71.Bevel
end
end
end

/- BevelMoment -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item (c d h e n g : ℕ) := c+d*n+h*g+e*(n-g+1).choose 2

theorem pole_twice (n : ℕ) : 2*(((n+1).choose 2:ℕ):ℤ) = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
    push_cast;ring

def budgetPoly (a c d h e g x M : ℤ) :=
  6*c + 3*d*(2*a+1-M) + 6*h*g + e*(3*x^2+6*x+2-3*(x+1)*M+M^2)

theorem item_row {g : ℕ} (ha : g+n ≤ a) (c d h e : ℕ) :
    6*((∑ i ∈ range n,item c d h e (a-i) g : ℕ):ℤ) =
      (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
    have he := pole_twice (a-n-g)
    rw [Nat.cast_sub (by omega : g≤a-n),Nat.cast_sub (by omega : n≤a)] at he
    rw [item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : n≤a)]
    rw [Nat.cast_succ]
    unfold budgetPoly
    linear_combination (3*(e:ℤ))*he

def stepPoly (d h e x M : ℤ) := 6*d-12*h+e*(18*x+18-10*M)

theorem shift_poly (a c d h e g x M i : ℤ) :
    budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
    budgetPoly a c d h e g x M + stepPoly d h e x M*i + 28*e*i^2 := by
  unfold budgetPoly stepPoly
  ring

def quinticSum (r M A B C n : ℤ) :=
  quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
    2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
      5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)

theorem quintic_sum (r M A B C : ℤ) (n : ℕ) :
    60*(∑ i ∈ range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
      quinticSum r M A B C n := by
  induction n with
  | zero => simp [quinticSum,quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quinticSum quadraticSum
    ring

end FS16Aster71.Bevel
end
end
end BevelMoment

section BevelTotals
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

def edgeMoment (a w Y₀ c d h e r : ℕ) :=
  let M : ℤ := (Y₀:ℤ)-r
  let G : ℤ := (w:ℤ)-r
  let x₀ : ℤ := (a:ℤ)-G
  quinticSum r M (budgetPoly a c d h e G x₀ M)
    (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))

def edgeItem (a w Y₀ c d h e j : ℕ) :=
  weightRow j * ∑ i ∈ range (Y₀-j), item c d h e (a-i) (w-j)

theorem moment_sum (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (hr : r ≤ 1) (c d h e : ℕ) :
    360*((∑ k ∈ range ((Y₀+1-r)/2), edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
      edgeMoment a w Y₀ c d h e r := by
  unfold edgeMoment
  dsimp only
  rw [←quintic_sum,Nat.cast_sum,show (360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have he : 2*j+r<Y₀ := by omega
  have hn : w-(2*j+r)+(Y₀-(2*j+r)) ≤ a := by omega
  rw [edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
    show (2*j+r)/2=j by omega,show (2*j+r+1)/2=j+r by omega,
    Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega : 2*j+r ≤ w)]
  push_cast
  rw [show (Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
      show (w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
      show (a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
      shift_poly]
  ring

def sumByParity (a w Y₀ c d h e : ℕ) :=
  (edgeMoment a w Y₀ c d h e 0 + edgeMoment a w Y₀ c d h e 1).toNat / 360

theorem sumByParity_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    sumByParity a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [sumByParity,←moment_sum ha hw (by decide : 0≤1),←moment_sum ha hw (by decide : 1≤1),
    Nat.sub_zero,Nat.add_sub_cancel]
  change _ = ∑ j ∈ range Y₀,edgeItem a w Y₀ c d h e j
  rw [twos (edgeItem a w Y₀ c d h e) Y₀]
  simp only [add_zero]
  omega

/-- The weight of a row contributes only its first three binomial moments. -/
def μOne (r M n : ℤ) := quinticSum r M 3 0 0 n
def μTwo (r M n : ℤ) := quinticSum r M (3*(M-1)) (-6) 0 n
def μThree (r M n : ℤ) := quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n

theorem splitTier (r M n A B C : ℤ) :
    quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
    A*μOne r M n + B*μTwo r M n + C*μThree r M n := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  ring

def leadTier (a w Y₀ c d h e : ℤ) :=
  2*(c+d*a+h*(w+1-Y₀)) + e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier (a w Y₀ d h e : ℤ) := 2*h+4*e-d-3*e*(a+Y₀-w)

theorem tier_formula (r Y₀ n a w c d h e : ℤ) :
    quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
      (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
      leadTier a w Y₀ c d h e * μOne r (Y₀-r) n +
      midTier a w Y₀ d h e * μTwo r (Y₀-r) n + (7*e)*μThree r (Y₀-r) n := by
  rw [←splitTier]
  unfold budgetPoly stepPoly leadTier midTier
  congr 1 <;> ring

theorem evenTiers (n : ℤ) :
    μOne 0 (2*n) n + μOne 1 (2*n-1) n = 60*n*(n+1)^2*(n+2) ∧
    μTwo 0 (2*n) n + μTwo 1 (2*n-1) n = 12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
    μThree 0 (2*n) n + μThree 1 (2*n-1) n = 2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem oddTiers (n : ℤ) :
    μOne 0 (2*n+1) (n+1) + μOne 1 (2*n) n = 30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
    μTwo 0 (2*n+1) (n+1) + μTwo 1 (2*n) n = 12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
    μThree 0 (2*n+1) (n+1) + μThree 1 (2*n) n = 2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

def binomialTotals (y : ℕ) : ℕ × ℕ × ℕ :=
  let n := y/2
  if y%2=0 then
    (60*n*(n+1)^2*(n+2),12*n*(n+1)*(n+2)*(4*n^2+3*n-2),
     2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3))
  else
    (30*(n+1)*(n+2)*(2*n^2+6*n+3),12*n*(n+1)*(n+2)*(4*n^2+13*n+8),
     2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9))

theorem binomialTotals_eq (y : ℕ) :
    μOne 0 y ((↑((y+1)/2:ℕ))) + μOne 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).1 ∧
    μTwo 0 y ((↑((y+1)/2:ℕ))) + μTwo 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.1 ∧
    μThree 0 y ((↑((y+1)/2:ℕ))) + μThree 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.2 := by
  unfold binomialTotals
  generalize hn : y/2=n
  by_cases he : y%2=0
  · rw [if_pos he,show (y+1)/2=n by omega,show (y:ℤ)=2*(n:ℤ) by omega]
    obtain ⟨h₁,h₂,h₃⟩ := evenTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 1≤n+1 by omega),
        Nat.cast_sub (show 2≤4*(n+1)^2+3*(n+1) by omega),
        Nat.cast_sub (show 3≤8*(n+1)^2+8*(n+1) by omega)]
      push_cast
      simp
  · rw [if_neg he,show (y+1)/2=n+1 by omega,show (y:ℤ)=2*(n:ℤ)+1 by omega,
      Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    obtain ⟨h₁,h₂,h₃⟩ := oddTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
        Nat.cast_sub (show 9≤8*(n+1)^2+16*(n+1) by omega)]
      push_cast
      simp

def fastRows (a w y c d h e : ℕ) :=
  if y=0 then 0 else
  let x := a+y-w
  let (u,v,t) := binomialTotals y
  ((2*(c+d*a+h*(w+1))+e*x*x)*u + (2*h+4*e)*v + 7*e*t -
    ((2*h*y+e*x)*u + (d+3*e*x)*v))/360

theorem tier_sum (a w y c d h e : ℕ) :
    edgeMoment a w y c d h e 0 + edgeMoment a w y c d h e 1 =
    leadTier a w y c d h e * ↑(binomialTotals y).1 +
    midTier a w y d h e * ↑(binomialTotals y).2.1 + (7*(e:ℤ))*↑(binomialTotals y).2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := binomialTotals_eq y
  unfold edgeMoment
  dsimp only
  rw [tier_formula,tier_formula,←h₁,←h₂,←h₃]
  rw [Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
  ring

theorem packed_eq {a w : ℕ} (ha : w≤a) (y c d h e : ℕ) :
    fastRows a w y c d h e = sumByParity a w y c d h e := by
  unfold fastRows sumByParity
  rw [tier_sum]
  split
  · subst y
    norm_num [binomialTotals]
  · dsimp only
    have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
    rw [sub]
    congr 2
    unfold leadTier midTier
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
    push_cast
    ring

theorem fastRows_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    fastRows a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [packed_eq (by omega : w≤a),sumByParity_eq ha hw]

end FS16Aster71.Bevel
end
end
end BevelTotals
end

/- DoubleUpper -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section DoubleUpper
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.DoubleCut
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def marks (a w l q₀ m : ℕ) :=
  (Hinge.pool a w l q₀).sigma (fun x => range (Hinge.charge w l q₀ m x))

def amount (a w l q₀ m : ℕ) :=
  ∑ x ∈ Hinge.pool a w l q₀,Hinge.charge w l q₀ m x

theorem mark_count (a w l q₀ m : ℕ) : (marks a w l q₀ m).card = amount a w l q₀ m := by
  simp [marks,card_sigma,amount]

def targets (α : k) (a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(marks a w l q₀ m) => col α m j.val.1 j.val.2)

instance target_finite : Module.Finite k (targets α a w l q₀ m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem target_bound (α : k) (a w l q₀ m : ℕ) :
    finrank k (targets α a w l q₀ m) ≤ amount a w l q₀ m := by
  rw [targets,←mark_count,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem mark_mem (hx : x ∈ Hinge.pool a w l q₀) (hi : i < Hinge.charge w l q₀ m x) (α : k) :
    col α m x i ∈ targets α a w l q₀ m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_in (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ m := by
  let q := a+b+c+d
  let U := (targets α n w l q₀ m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ targets α n w l q₀ m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d≤q₀ → h < Tickets.Joint.fee w l q₀ m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ targets α n w l q₀ m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact mark_mem (x:=vec a b c d) (Hinge.inside.mpr
        ⟨by rw [deg_eq];exact he ▸ ha,by rw [ord_eq];exact hw,hd,hc⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ targets α n w l q₀ m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_in α h m ha hw hd hc)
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

theorem times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem term_in (α β : k) (m : ℕ) (hx : x ∈ Hinge.pool a w l q₀) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α a w l q₀ m := by
  obtain ⟨ha,hw,hl,hc⟩ := Hinge.inside.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
    Matrix.head_cons,Matrix.tail_cons]
  have ht := times α β m ha hw hl hc (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def area (α β : k) (a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  (cell k a w l q₀).map (channel α β m)

theorem area_le (α β : k) (a w l q₀ m : ℕ) :
    area α β a w l q₀ m ≤ targets α a w l q₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => term_in α β m (member.mp hF x hx) _

instance area_finite : Module.Finite k (area α β a w l q₀ m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_bound (α β : k) (a w l q₀ m : ℕ) :
    finrank k (area α β a w l q₀ m) ≤ amount a w l q₀ m :=
  (Submodule.finrank_mono (area_le ..)).trans (target_bound ..)


end FS16Aster71.DoubleCut
end
end
end DoubleUpper

section DoubleRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.DoubleCut
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
abbrev PairedC (k : Type) [Field k] (a w z q₀ m : ℕ) :=
  seriesSpace k (Hinge.pool a w z q₀) ord × seriesSpace k (Hinge.pool a w z q₀) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z q₀ m : ℕ) :
    PairedC k a w z q₀ m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z q₀ m) :
    registerC α β s₀ a w z q₀ m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z q₀ m) = Hinge.space a w z q₀ 1 m := by
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) ord) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) ord)
  letI : Module.Free k (seriesSpace k (Hinge.pool a w z q₀) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (Hinge.pool a w z q₀) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,Hinge.space]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := Hinge.inside.mp hx
  rw [rest,one_mul]
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z q₀ : ℕ) (hm : a+2*w ≤ m) :
    Hinge.space a w z q₀ 1 m ≤ finrank k (area α β a w z q₀ m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z q₀ m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z q₀ m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ area α β a w z q₀ m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z q₀ m v,Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property)),rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ hm] at h
  exact h

def BalancedC (a w z q₀ n : ℕ) :=
  a+2*w ≤ n ∧ amount a w z q₀ n ≤ Hinge.space a w z q₀ 1 n

def columnListC (α : k) (a w z q₀ m : ℕ) (j : ↥(marks a w z q₀ m)) :=
  col α m j.val.1 j.val.2

theorem loss_incC (hm : m ≤ n) (w z q₀ : ℕ) (x : Shape) : Hinge.charge w z q₀ m x ≤ Hinge.charge w z q₀ n x :=
  Nat.sub_le_sub_right hm _

variable [CharP k 2130706433]

theorem BalancedC.full (h : BalancedC a w z q₀ n) (α β : k) :
    area α β a w z q₀ n = targets α a w z q₀ n :=
  Submodule.eq_of_le_of_finrank_le (area_le ..)
    ((target_bound ..).trans (h.2.trans (high_lowerC α β z q₀ h.1)))

theorem BalancedC.free (h : BalancedC a w z q₀ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(marks a w z q₀ n) ≤ finrank k (targets α a w z q₀ n)
  rw [Fintype.card_coe,mark_count,←h.full α α]
  exact h.2.trans (high_lowerC α α z q₀ h.1)

theorem BalancedC.smaller (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    area α β a w z q₀ m = targets α a w z q₀ m := by
  apply le_antisymm (area_le ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
  have hc := mark_mem hx ((mem_range.mp hi).trans_le (loss_incC hm _ _ _ _)) α
  rw [←h.full α β] at hc
  obtain ⟨F,hF,he⟩ := hc
  exact ⟨F,hF,project_smaller hm he⟩

def liftColumnC (a w z q₀ : ℕ) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    ↥(marks a w z q₀ n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < Hinge.charge w z q₀ n j.val.1
    unfold Hinge.charge Tickets.Joint.fee at hh ⊢
    omega⟩

theorem column_injC (a w z q₀ : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z q₀ hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(marks a w z q₀ m)) :
    columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(marks a w z q₀ m) → k)
    (hc : ∑ j, c j • columnListC α a w z q₀ m j = 0) :
    ∑ j, c j • columnListC α a w z q₀ n (liftColumnC a w z q₀ hm j) = 0 := by
  let u (j : ↥(marks a w z q₀ m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem BalancedC.independent (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((h.free α).comp _ (column_injC a w z q₀ hm)) c (lift_relationC hm c hc)

theorem BalancedC.rank (h : BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) :
    finrank k (area α β a w z q₀ m) = amount a w z q₀ m := by
  rw [h.smaller hm]
  have he := finrank_span_eq_card (h.independent hm α)
  rw [Fintype.card_coe,mark_count] at he
  exact he


end FS16Aster71.DoubleCut
end
end
end DoubleRank
end

/- BevelRank -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelRank
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def liftJet (β : k) (s₀ : Scales k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]

theorem lift_stable (β : k) (s₀ : Scales k) : Contact.Stable (liftJet β s₀) := by
  intro i
  rw [liftJet,aeval_X]
  fin_cases i
  · exact Submodule.sub_mem _ (var_box 0) (const_box _)
  · exact var_box 1
  · exact coeff_box _ (var_box 2)
  · exact coeff_box _ (var_box 3)

theorem lift_form (α β : k) (s₀ : Scales k) (x : Shape) (i : ℕ) :
    tube α β (liftJet β s₀ (monomial x (localX α^i))) = colForm α x i := by
  rw [mono_eq]
  simp only [liftJet,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,tube_X,tube_C,
    map_sub,algebraMap_eq,colForm,unitJet,Jet.raw,lineX]
  rw [show cc s₀.A * (-2*xx 1) = -xx 1 by linear_combination -(xx 1)*s₀.two,
      show cc s₀.B * (6*xx 2) = xx 2 by linear_combination (xx 2)*s₀.six]
  ring

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ L m : ℕ) :
    area α β a w z q₀ L m = targets α a w z q₀ L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  refine ⟨_,stable_cap (lift_stable β s₀) (F:=monomial j.val.1 (localX α ^ j.val.2)) ?_,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx

def drop (i : ℕ) (x : Shape) := vec (x 0-i) (x 1) (x 2) (x 3)

theorem drop_ok (hx : x ∈ tiles a w z q₀ L) : offset L x.degree ≤ x 0 := by
  have h := (mem_filter.mp hx).2
  rw [slope_eq,deg_eq] at h
  rw [offset,deg_eq]
  omega

theorem drop_inj (hx : i ≤ x 0) (hy : i ≤ y 0) (he : drop i x = drop i y) : x = y := by
  have h (j : Coord) := DFunLike.congr_fun he j
  have h₀ : x 0-i = y 0-i := h 0
  ext j
  fin_cases j
  · change x 0 = y 0
    omega
  · exact h 1
  · exact h 2
  · exact h 3

theorem drop_form (α : k) (j : ℕ) (hx : i ≤ x 0) :
    colForm α x j = lead α ^ i * colForm α (drop i x) j := by
  change (unitJet α).raw j (x 0) (x 1) (x 2) (x 3) =
    lead α ^ i * (unitJet α).raw j (x 0-i) (x 1) (x 2) (x 3)
  simp only [Jet.raw,unitJet]
  conv => lhs; rw [←Nat.add_sub_of_le hx,pow_add]
  ring

theorem lead_cancel (h : lineX α ^ m ∣ lead α ^ i * F) : lineX α ^ (m-i) ∣ F := by
  let U := xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3
  have eu : lead α = lineX α * U := by unfold U lead;ring
  have hn : ¬lineX α ∣ U := by
    intro hd
    have h₀ : lineX α ∣ xx 0 := by
      have he : U = xx 0 + lineX α*(xx 1 + lineX α*xx 2 + lineX α^2*xx 3) := by
        unfold U; ring
      rw [he] at hd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd
    have ht := map_dvd (MvPolynomial.eval (fun _ : Coord => (1 : Polynomial k))) h₀
    rw [lineX,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
    exact (Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
  rw [eu,mul_pow,mul_assoc] at h
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun hh => hn ((line_prime α).dvd_of_dvd_pow hh))
    (cancel_line h)

end FS16Aster71.Bevel
end
end
end BevelRank

section BevelFree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev Idx (a w z q₀ L m : ℕ) := ↥(keys a w z q₀ L m)
def layer (a w z q₀ L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  exact drop_ok (mem_sigma.mp j.val.property).1

def smaller (j : ↥(layer a w z q₀ L m q)) :
    ↥(DoubleCut.marks a w z q₀ (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,_⟩ := tile.mp hx
    refine mem_sigma.mpr ⟨Hinge.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
    · rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    · rw [ord_eq] at hw ⊢
      exact hw
    rw [congrArg (offset L) (degree_at j)]
    exact hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem cut_rows {ι : Type} [Fintype ι] (f : ι → Form k) (d : ι → ℕ) (c : ι → k)
    (hf : ∀ j, IsHomogeneous (f j) (d j)) (hr : lineX α ^ m ∣ ∑ j, c j • f j) (q : ℕ) :
    lineX α ^ m ∣ ∑ j : ↥(univ.filter (fun j => q = d j)), c j.val • f j.val := by
  let B := (homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
  have he : lineX α ^ m ∣ B (∑ j, c j • f j) := by
    rw [line_coeff] at hr ⊢
    intro x
    rw [LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
    split
    · exact hr x
    exact dvd_zero _
  rw [map_sum] at he
  rw [sum_coe_sort _ (fun j => c j • f j),sum_filter]
  refine Eq.mp (congrArg (fun v => lineX α ^ m ∣ v) (sum_congr rfl ?_)) he
  intro i _
  rw [map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
  split <;> simp

variable [CharP k 2130706433]

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      DoubleCut.columnListC α a w z q₀ (m-offset L q) (smaller i)) :=
    (h.independent ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ L m) = bill a w z q₀ L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end FS16Aster71.Bevel
end
end
end BevelFree
end

/- Arc023 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

namespace Axis
variable {A : Axis k} {z : k} {g₀ : Polynomial k}

def residue (A : Axis k) (D : Polynomial k) (z : k) (g₀ : Polynomial k) :=
  D ∣ (Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.factorAt z

variable {T : Type} [CommRing T] {φ : Form k →+* T}

theorem gap_trace (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀)) :
    φ (cc D) ∣ (labelRead z φ A.gapLine).coeff 0 := by
  have hx := map_dvd φ (map_dvd cc hr)
  rw [map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
  have hy := dvd_mul_of_dvd_left ht (φ (cc (A.factorAt z)))
  rw [sub_mul] at hy
  rw [read_at,A.label_gap,map_sub,map_mul φ (xx 0)]
  have hh := dvd_sub hx hy
  rwa [sub_sub_sub_cancel_right] at hh

theorem pull (hr : A.residue D z g₀)
    (ht : φ (cc D) ∣ φ (xx 0)-φ (cc g₀))
    (hp : P ∈ rack k l a w) (hq : Q.natDegree≤l)
    (hc : A.swap l P-LC H*Q ∈ atPole D a) (i : ℕ) :
    ∃ G,φ (cc D)^(a-i) ∣ φ (cc (A.determinant^l)*atLabel z i P-H*G) := by
  have he := A.lift (read_const z φ (cc D)) hp hq hc (gap_trace hr ht) i
  rw [read_at,map_sub (atLabel z i),←map_pow LC,label_mul,label_mul,←map_pow cc] at he
  exact ⟨_,he⟩

end Axis
end FS16Aster71.Banner
end
end

/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def Light (h : ℕ) (F : Form k) := ∀ x,(F.coeff x).natDegree<h

theorem Light.zero (hh : 0<h) : Light h (0 : Form k) := by
  intro x
  simp [hh]

theorem Light.add (hF : Light h F) (hG : Light h G) : Light h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))

theorem Light.sum {ι : Type} (hh : 0<h) (T : Finset ι) (f : ι → Form k)
    (hf : ∀ i ∈ T,Light h (f i)) : Light h (∑ i ∈ T,f i) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty];exact zero hh
  | @insert a T ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

theorem Light.nat_mul (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h ((n:Form k)*F) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul];exact zero hh
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.add hF

theorem Light.mul_var (hh : 0<h) (hF : Light h F) (i : Coord) : Light h (F*xx i) := by
  intro x
  rw [MvPolynomial.coeff_mul_X']
  split
  · exact hF _
  rw [Polynomial.natDegree_zero]
  exact hh

theorem Light.mul_pow (hh : 0<h) (hF : Light h F) (n : ℕ) : Light h (F*xx 0^n) := by
  induction n with
  | zero => rw [pow_zero,mul_one];exact hF
  | succ n ih => rw [pow_succ,←mul_assoc];exact ih.mul_var hh _

theorem slab_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) : Light h (P.coeff i) :=
  ((thin_column hh).mp ((in_slab.mp hP).2 i)).2

theorem taylor_light (hh : 0<h) (hP : P ∈ slab k l a w h) (i : ℕ) :
    Light h ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply Light.sum hh
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  exact ((slab_light hh hP _).nat_mul hh _).mul_pow hh _

end FS16Aster71.Banner
end
end

/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem Light.cancel (hF : Light D.natDegree F) (h : cc D ∣ F) : F=0 := by
  obtain ⟨G,rfl⟩ := h
  by_contra he
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr he
  have hm : (cc D*G).coeff x ≠ 0 := MvPolynomial.mem_support_iff.mp hx
  have hd := hF x
  rw [MvPolynomial.coeff_C_mul] at hm hd
  exact (Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd

theorem residue_dvd (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : tangent k ^ b ∣ P := by
  have hz : LV^b ∣ Polynomial.taylor (xx 0) P := by
    refine Polynomial.X_pow_dvd_iff.mpr fun i hi => ?_
    have hh := (dvd_pow_self (cc D) (show b-i ≠ 0 by omega)).trans (he i hi)
    rw [map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
      Polynomial.coeff_C_mul] at hh
    exact (taylor_light hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
  obtain ⟨S,hs⟩ := hz
  refine ⟨Polynomial.taylor (-(xx 0)) S,?_⟩
  apply Polynomial.taylor_injective (xx 0)
  rw [tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]

theorem residue_pole (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree) :
    P ∈ atPole D b ↔ tangent k ^ b ∣ P := by
  constructor
  · intro h
    apply residue_dvd (Q:=(0:Labels k)) hD hP
    have hh : P-LC (cc D)*(0:Labels k)=P := by simp
    rw [hh]
    exact h
  rintro ⟨Q,rfl⟩
  exact tangent_mem D b Q

theorem pole_separate (hD : 0<D.natDegree) (hP : P ∈ slab k l a w D.natDegree)
    (he : P-LC (cc D)*Q ∈ atPole D b) : P ∈ atPole D b :=
  (residue_pole hD hP).mpr (residue_dvd hD hP he)

end FS16Aster71.Banner
end
end

/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem box_zero_var : xx 0 ∈ box k 1 0 0 := by
  refine mem_box.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [entry,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_column (hh : 0<h) (hF : F ∈ physical k a w w 0 h) :
    xx 0 * F ∈ physical k (a+1) w w 0 h := by
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  refine (thin_column hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using mul_box box_zero_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_column (hh : 0<h) (hF : xx 0 * F ∈ physical k a w w 0 h) :
    F ∈ physical k (a-1) w w 0 h ∧ (a=0 → F=0) := by
  by_cases he : F=0
  · exact ⟨by rw [he];exact Submodule.zero_mem _,fun _ => he⟩
  obtain ⟨hb,hf⟩ := (thin_column hh).mp hF
  have hx : xx 0 ≠ 0 := MvPolynomial.X_ne_zero _
  rw [full_box,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
    Raw.index_mul hx he] at hb
  refine ⟨(thin_column hh).mpr ⟨full_box.mpr ⟨by omega,by omega⟩,fun x => ?_⟩,by omega⟩
  rw [←MvPolynomial.coeff_X_mul x 0 F]
  exact hf _

theorem column_mono (ha : a≤b) : physical k a w w 0 h ≤ physical k b w w 0 h := by
  intro F hF
  refine phys_mem.mpr fun x hx => ⟨?_,(phys_mem.mp hF x hx).2⟩
  exact mem_box.mp (box_mono ha le_rfl le_rfl (phys_le hF)) x hx

end FS16Aster71.Banner
end
end

/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tangent_ne (k : Type) [Field k] : tangent k ≠ 0 := Polynomial.X_sub_C_ne_zero _

theorem tangent_degree (k : Type) [Field k] : (tangent k).natDegree=1 :=
  Polynomial.natDegree_X_sub_C _

theorem tangent_coeff (Q : Labels k) (i : ℕ) :
    (tangent k*Q).coeff i=(LV*Q).coeff i - xx 0 * Q.coeff i := by
  have he : tangent k * Q = LV*Q-LC (xx 0)*Q := _root_.sub_mul LV (LC (xx 0)) Q
  rw [he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]

theorem raise_tangent (hh : 0<h) (hP : P ∈ slab k l a w h) :
    tangent k*P ∈ slab k (l+1) (a+1) w h := by
  obtain ⟨hd,hc⟩ := in_slab.mp hP
  refine in_slab.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_column hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact column_mono (by omega) (hc i)

theorem drop_rows (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) (i : ℕ) :
    P.coeff i ∈ physical k (a-1) w w 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_column hh
    have he := (in_slab.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (column_mono (Nat.sub_le _ _) ih.1)).mp he

theorem drop_tangent (hh : 0<h) (hP : tangent k*P ∈ slab k l a w h) :
    P ∈ slab k (l-1) (a-1) w h ∧ (a=0 → P=0) := by
  refine ⟨in_slab.mpr ⟨?_,fun i => (drop_rows hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_slab.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_rows hh hP i).2 ha

end FS16Aster71.Banner
end
end

/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem raise_iterate (hh : 0<h) (hP : P ∈ slab k l a w h) (b : ℕ) :
    tangent k ^ b * P ∈ slab k (l+b) (a+b) w h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_tangent hh ih

theorem drop_iterate (hh : 0<h) (hP : tangent k ^ b * P ∈ slab k l a w h) :
    P ∈ slab k (l-b) (a-b) w h ∧ (a < b → P=0) := by
  induction b generalizing l a with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_tangent hh hP
    obtain ⟨hs,hz⟩ := ih hq
    rw [Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderBox (k : Type) [Field k] (l a w h b : ℕ) :=
  if b≤a then slab k (l-b) (a-b) w h else ⊥

theorem residue_kernel (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    slab k l a w D.natDegree ⊓ atPole D b =
      (remainderBox k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD hp).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_iterate hD hp
    rw [remainderBox]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderBox] at hP
  split at hP
  · rename_i ha
    have hh := raise_iterate hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end FS16Aster71.Banner
end
end

/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M N L : Type} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]

theorem same_finite (V : Submodule k M) (f : M →ₗ[k] N) (g : M →ₗ[k] L)
    (h : ∀ x,f x = 0 ↔ g x = 0) [Module.Finite k (V.map g)] :
    Module.Finite k (V.map f) := by
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact h x
  have hg : Module.Finite k (LinearMap.range (g.domRestrict V)) := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  rw [←LinearMap.range_domRestrict]
  have hh := Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
  have hg' : Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)) := by
    rw [LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
    exact hh
  exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange

theorem image_kernel (V W : Submodule k M) [Module.Finite k V] :
    finrank k (V.map W.mkQ)+finrank k (V ⊓ W : Submodule k M)=finrank k V := by
  have hg := (W.mkQ.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
  exact hg

theorem inj_map_dim (V : Submodule k M) {f : M →ₗ[k] N} (hf : Function.Injective f) :
    finrank k (V.map f) = finrank k V := by
  rw [←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
  exact fun _ _ he => Subtype.ext (hf he)

theorem add_dim (V W : Submodule k M) [Module.Finite k V] [Module.Finite k W]
    (h : Disjoint V W) :
    finrank k (V ⊔ W : Submodule k M)=finrank k V+finrank k W := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [disjoint_iff.mp h,finrank_bot,add_zero] at he
  exact he

end FS16Aster71.Banner
end
end

/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def testPole (D : Polynomial k) (b : ℕ) :=
  Submodule.mkQ (R:=k) (M:=Labels k) (atPole D b)

def poleImage (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (testPole D b)

def poleHead (D : Polynomial k) (l a w b : ℕ) :=
  (slab k l a w D.natDegree).map (testPole D b)

def liftPole (D : Polynomial k) (b : ℕ) :=
  (testPole D b).comp (LinearMap.mulLeft k (LC (cc D)))

def poleTail (D : Polynomial k) (l a w b : ℕ) :=
  (rack k l a w).map (liftPole D b)

theorem pole_eq_zero : (testPole D b) P=0 ↔ P ∈ atPole D b := by
  unfold testPole
  rw [←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=Labels k) (atPole D b)]

theorem lift_apply (D : Polynomial k) (b : ℕ) (P : Labels k) :
    liftPole D b P=(testPole D b) (LC (cc D)*P) := rfl

theorem lift_zero (hD : D≠0) (b : ℕ) (P : Labels k) :
    liftPole D (b+1) P=0 ↔ (testPole D b) P=0 := by
  rw [lift_apply,pole_eq_zero,pole_eq_zero,pole_shift hD]

theorem pole_sum (hD : 0 < D.natDegree) (l a w b : ℕ) :
    poleImage D l a w b=poleHead D l a w b ⊔ poleTail D l a w b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_labels hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono slab_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,rack_const D hP,rfl⟩

theorem pole_split (hD : 0 < D.natDegree) (l a w b : ℕ) :
    Disjoint (poleHead D l a w b) (poleTail D l a w b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance head_finite : Module.Finite k (poleHead D l a w b) := by
  unfold poleHead
  infer_instance

end FS16Aster71.Banner
end
end

/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

theorem shift_finite (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) (hg : Module.Finite k (V.map W.mkQ)) :
    Module.Finite k (V.map (U.mkQ.comp f)) := by
  refine same_finite V _ W.mkQ fun x => ?_
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem shift_rank (V U W : Submodule k M) (f : M →ₗ[k] M)
    (h : ∀ x,f x ∈ U ↔ x ∈ W) :
    finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ) := by
  apply Contact.same_rank
  intro x
  rw [LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
    Submodule.ker_mkQ,Submodule.ker_mkQ]
  exact h x

theorem finite_sup (V W : Submodule k M) (hV : Module.Finite k V) (hW : Module.Finite k W) :
    Module.Finite k (V ⊔ W : Submodule k M) := by infer_instance

end FS16Aster71.Banner
end
end

/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {M : Type} [AddCommGroup M] [Module k M]

def contraction (U W : Submodule k M) (g : M →ₗ[k] M) := (U ⊔ W.map g).mkQ

theorem contract_zero (U W : Submodule k M) (g : M →ₗ[k] M) (x : M) :
    contraction U W g x=0 ↔ ∃ y ∈ W,x-g y ∈ U := by
  rw [contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_right];exact hu⟩
  rintro ⟨y,hy,h⟩
  exact ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

theorem contract_rank (V U W S : Submodule k M) (g f : M →ₗ[k] M)
    (hv : Module.Finite k (V.map U.mkQ))
    (hS : ∀ x ∈ S,f x ∈ V) (hw : ∀ x ∈ W,g x ∈ V) (hg : ∀ x,g x ∈ U ↔ x ∈ U) :
    finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
      ≤ finrank k (V.map U.mkQ) := by
  let T := W.map (U.mkQ.comp g)
  let z := T.mkQ.comp U.mkQ
  have ht : T ≤ V.map U.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hw x hx,rfl⟩
  have he : ∀ x,contraction U W g x=0 ↔ z x=0 := by
    intro x
    change _ ↔ T.mkQ (U.mkQ x)=0
    rw [contract_zero,←LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · rintro ⟨y,hy,hh⟩
      rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
      exact ⟨y,hy,hh.symm⟩
    rintro ⟨y,hy,hh⟩
    refine ⟨y,hy,?_⟩
    rw [←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact hh.symm
  have hf : Module.Finite k (V.map z) := by
    unfold z
    rw [Submodule.map_comp]
    infer_instance
  have hs : S.map f ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hS x hx
  rw [Contact.same_rank _ _ (z.comp f) (fun x => he (f x)),Submodule.map_comp,
    ←shift_rank W U U g hg]
  exact (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
    (Contact.cut_domain V _ T ht).le

end FS16Aster71.Banner
end
end

/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_factor (hH : Raw.Atom R H) (hD : D≠0) (n : ℕ) :
    ¬ H ∣ cc D ^ n := by
  intro hd
  have hg := Raw.degree_factor (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
  rw [←map_pow,MvPolynomial.totalDegree_C] at hg
  exact hH.degree_pos.not_ge hg

theorem pole_cancel (hH : Raw.Atom R H) (hD : D≠0) :
    LC H*P ∈ atPole D b ↔ P ∈ atPole D b := by
  refine ⟨fun hh i hi => ?_,fun h => pole_mul h _⟩
  have h₁ := hh i hi
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
  obtain ⟨F,hF⟩ := h₁
  have hg : H ∣ cc D ^ (b-i)*F := hF ▸ dvd_mul_right _ _
  obtain ⟨G,rfl⟩ := (hH.prime.dvd_or_dvd hg).resolve_left (pole_factor hH hD _)
  refine ⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
  rw [hF,mul_left_comm]

theorem stretch (hh : H ∈ box k c u u) (hc : c≤a) (hu : u≤w)
    (hP : P ∈ rack k l (a-c) (w-u)) : LC H*P ∈ rack k l a w := by
  obtain ⟨hd,hp⟩ := in_rack.mp hP
  refine in_rack.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  have he := mul_box hh (hp i)
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he

end FS16Aster71.Banner
end
end

/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

def lost (l a w b : ℕ) :=
  if b≤a then (l-b+1)*sizeBox (a-b) w else 0

theorem lost_eq (hj : j < l) (a w : ℕ) :
    lost l a w (j+1) =
      ∑ x ∈ sheets w,(l-j)*(a-prefixDegree x-j) := by
  unfold lost
  split
  · rename_i ha
    rw [size_sheet,mul_sum]
    refine sum_congr rfl fun x _ => congrArg₂ Nat.mul (by omega) (by omega)
  symm
  refine sum_eq_zero fun x _ => ?_
  rw [show a-prefixDegree x-j=0 by omega,mul_zero]

theorem sum_choose2 (n : ℕ) : ∑ i ∈ range (n+1),i=(n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem row_weight (hn : n≤l) (hb : n≤b) :
    (∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3 =
      (l+1)*∑ i ∈ range (n+1),i := by
  induction n generalizing b l with
  | zero => simp
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases l with
      | zero => omega
      | succ l =>
        have hh := ih (l:=l) (b:=b) (by omega) (by omega)
        rw [sum_range_succ',Nat.sub_zero,Nat.sub_zero]
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
          show (n+2).choose 2 = ∑ i ∈ range (n+2),i from (sum_choose2 _).symm,
          sum_range_succ (n:=n+1)]
        calc
          _ = ((∑ j ∈ range b,(l-j)*(n-j))+(n+2).choose 3)+
            ((l+1)*(n+1)+(∑ i ∈ range (n+1),i)+(n+1)) := by ring
          _ = _ := by rw [hh];ring

end FS16Aster71.Banner
end
end

/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem tail_finite (hn : D≠0) (ih : Module.Finite k (poleImage D l a w b)) :
    Module.Finite k (poleTail D l a w (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem tail_rank (hn : D≠0) (l a w b : ℕ) :
    finrank k (poleTail D l a w (b+1))=finrank k (poleImage D l a w b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (rack k l a w) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

end FS16Aster71.Banner
end
end

/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 1190
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem pole_initial (D : Polynomial k) (l a w : ℕ) : poleImage D l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem pole_finite (hD : 0<D.natDegree) (l a w b : ℕ) :
    Module.Finite k (poleImage D l a w b) := by
  induction b with
  | zero => rw [pole_initial];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (poleTail D l a w (b+1)) :=
      tail_finite hn ih
    rw [pole_sum hD]
    exact finite_sup (poleHead D l a w (b+1)) (poleTail D l a w (b+1)) head_finite ht

theorem step_rank (hD : 0<D.natDegree) (l a w b : ℕ) :
    finrank k (poleImage D l a w (b+1))=
      finrank k (poleHead D l a w (b+1))+finrank k (poleImage D l a w b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := pole_finite hD l a w b
  have ht : Module.Finite k (poleTail D l a w (b+1)) :=
    tail_finite hn hi
  rw [pole_sum hD]
  have he := @add_dim k _ _ _ _ (poleHead D l a w (b+1)) (poleTail D l a w (b+1))
    head_finite ht (pole_split hD l a w (b+1))
  rw [he]
  exact congrArg (finrank k (poleHead D l a w (b+1)) + ·) (tail_rank hn l a w b)

theorem head_rank (hD : 0<D.natDegree) (hl : b≤l) (a w : ℕ) :
    finrank k (poleHead D l a w b)+D.natDegree*lost l a w b =
      D.natDegree*((l+1)*sizeBox a w) := by
  have hr := image_kernel (M:=Labels k) (slab k l a w D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [residue_kernel hD hl,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderBox k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,slab_dim] at hr
  change finrank k (poleHead D l a w b)+finrank k (remainderBox k l a w D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [lost,remainderBox]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,slab_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

end FS16Aster71.Banner
end
end

/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Biv

theorem loss_total (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    (∑ j ∈ range b,lost l a w (j+1))+poleBox a w+(l+1)*derBox a w =
      (l+1)*degBox a w := by
  have hq : ∑ j ∈ range b,lost l a w (j+1) =
      ∑ x ∈ sheets w,∑ j ∈ range b,(l-j)*(a-prefixDegree x-j) := by
    rw [sum_comm (s:=sheets w)]
    exact sum_congr rfl fun j hj => lost_eq ((mem_range.mp hj).trans_le hb) a w
  rw [hq,poleBox,der_sheet,deg_sheet,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp := (prefix_le hx).trans hw
  have hn : a-prefixDegree x≤b := by omega
  rw [row_weight (hn.trans hb) hn,show a+1-prefixDegree x=a-prefixDegree x+1 by omega,
    sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]

end FS16Aster71.Banner
end
end

/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

theorem depth_rank (hD : 0<D.natDegree) (hb : b≤l) (a w : ℕ) :
    finrank k (poleImage D l a w b)+D.natDegree*(∑ j ∈ range b,lost l a w (j+1))=
      D.natDegree*(b*((l+1)*sizeBox a w)) := by
  induction b with
  | zero => rw [pole_initial,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [step_rank hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      head_rank hD hb,ih (by omega)]
    ring

theorem full_rank (hD : 0<D.natDegree) (hw : w≤a) (ha : a≤b) (hb : b≤l) :
    finrank k (poleImage D l a w b)+D.natDegree*((l+1)*degBox a w)=
      D.natDegree*((l+1)*(b*sizeBox a w+derBox a w)+poleBox a w) := by
  rw [←loss_total hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,depth_rank hD hb]
  ring

end FS16Aster71.Banner
end
end

/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem partial_tube_var (α β : k) (i : Coord) :
    6*lineX α*tube α β (pderiv 3 (xx i)) =
      lineX α*pderiv 2 (tube α β (xx i)) - pderiv 3 (tube α β (xx i)) := by
  have h₂ (j : Coord) : pderiv j (2:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  have h₆ (j : Coord) : pderiv j (6:Form k)=0 := by rw [←map_ofNat cc,pderiv_C]
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,h₂,h₆] <;> ring

theorem partial_tube (α β : k) (F : Form k) :
    6*lineX α*tube α β (pderiv 3 F) =
      lineX α*pderiv 2 (tube α β F) - pderiv 3 (tube α β F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    linear_combination hf + hg
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination tube α β (xx i)*hf + tube α β F*partial_tube_var α β i

theorem partial_local (i : Coord) (hh : lineX α^m ∣ F) :
    lineX α^m ∣ pderiv i F := by
  obtain ⟨G,rfl⟩ := hh
  rw [lineX,←map_pow,pderiv_C_mul]
  exact dvd_mul_right ..

theorem partial_drop [CharP k 2130706433] (hh : lineX α^m ∣ tube α β F) :
    lineX α^(m-1) ∣ tube α β (pderiv 3 F) := by
  have h : lineX α^m ∣ 6*lineX α*tube α β (pderiv 3 F) := by
    rw [partial_tube]
    exact dvd_sub (dvd_mul_of_dvd_right (partial_local 2 hh) _) (partial_local 3 hh)
  have h₆ := six_unit (cc)
  rw [mul_assoc] at h
  apply cancel_line
  rw [pow_one]
  obtain ⟨q,hq⟩ := h₆.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

end FS16Aster71.Contact
end
end

/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {T : M} {v₁ : Coord → M}

def arc (v₁ x : Coord → M) : Coord → M :=
  (fun i => x 0*v₁ i)+(fun i => x 1*tick v₁ i)+
    (fun i => x 2*tick (tick v₁) i)+(fun i => x 3*tick (tick (tick v₁)) i)

theorem moves.arc (h : moves T 0 v₁) (x : Coord → M) : moves T 0 (arc v₁ x) := by
  simpa only [mul_zero,zero_add,Contact.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
    (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))

theorem arc_eq (v₁ x : Coord → M) : arc v₁ x =
    ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
      x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0] := by
  ext i : 1
  fin_cases i <;> simp [arc,tick] <;> ring

def perturb (P Z₀ : Polynomial k) : Coord → Form k :=
  (fun i => cc (state P i)) + arc (fun i => cc (state Z₀ i)) xx

theorem perturb_moves {P Z₀ : Polynomial k} (hp : P.eval α = β) (hz : Z₀.eval α = 0) :
    moves (lineX α) (cc (Polynomial.C β)) (perturb P Z₀) := by
  have hh := (state_moves α P).map cc
  have he := (state_moves α Z₀).map cc
  rw [hp] at hh
  rw [hz,map_zero,map_zero] at he
  simpa only [add_zero,lineX,perturb] using hh.add (he.arc xx)

theorem perturb_pass [CharP k 2130706433] {P Z₀ : Polynomial k}
    (hp : P.eval α = β) (hz : Z₀.eval α = 0)
    (he : lineX α^m ∣ tube α β F) :
    lineX α^m ∣ aeval (perturb P Z₀) F :=
  (perturb_moves hp hz).passes cc he

end FS16Aster71.Contact
end
end

/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M : Type} [CommRing M] {v₀ v₁ : Coord → M} {J : Ideal M}

theorem solve_step {u b r : M} (hu : IsUnit u) (hb : b ∈ J) (hr : r ∈ J) :
    ∃ x ∈ J,b+u*x=r := by
  obtain ⟨t,he⟩ := hu.exists_right_inv
  refine ⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
  rw [←mul_assoc,he,one_mul]
  ring

theorem undo_arc (h₀ : IsUnit (v₀ 0)) (h₂ : IsUnit (2:M)) (h₆ : IsUnit (6:M))
    (hv : ∀ i,v₁ i ∈ J) : ∃ x : Coord → M,(∀ i,x i ∈ J) ∧ arc v₀ x = v₁ := by
  obtain ⟨x,hx,ex⟩ := solve_step h₀ (J.zero_mem) (hv 0)
  have hxi (i) := Ideal.mul_mem_right (v₀ i) J hx
  obtain ⟨y,hy,ey⟩ := solve_step h₀ (hxi 1) (hv 1)
  have hyi (n : M) (i) := Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
  obtain ⟨z,hz,ez⟩ := solve_step (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
  have hzi := Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
  obtain ⟨w,hw,ew⟩ := solve_step (h₆.mul h₀)
    (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
  refine ⟨![x,y,z,w],?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact hw
  rw [arc_eq]
  ext i : 1
  fin_cases i <;> simp
  · linear_combination ex
  · linear_combination ey
  · linear_combination ez
  linear_combination ew

end FS16Aster71.Contact
end
end

/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

def point (E : Type) [Field E] [Algebra (Polynomial k) E] (P : Polynomial k) : Coord → E :=
  fun i => algebraMap (Polynomial k) E (state P i)

theorem arc_map {U V : Type} [CommRing U] [CommRing V]
    (φ : U →+* V) (f g : Coord → U) (i : Coord) :
    φ (arc f g i) = arc (φ ∘ f) (φ ∘ g) i := by
  rw [arc_eq,arc_eq]
  fin_cases i <;> simp [map_ofNat]

theorem arrange {P Z₀ : Polynomial k} (y : Coord → MvPolynomial Coord E)
    (hy : arc (fun i => CE (point E Z₀ i)) y = XE) (F : Form k) :
    aeval y (toE (aeval (perturb P Z₀) F)) = around (point E P) (toE F) := by
  induction F using MvPolynomial.induction_on with
  | C p => simp [around]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X Q i hq =>
    simp only [map_mul,hq,map_X,aeval_X]
    congr 1
    rw [perturb,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
      arc_map,←AlgHom.coe_toRingHom,arc_map]
    have hC : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i => cc (state Z₀ i)) =
        (fun i => CE (point E Z₀ i)) := by
      ext i : 1
      simp [point]
    have hX : ((aeval y : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E) : MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx) = y := by
      ext i : 1
      simp
    rw [hC,hX,hy,around,aeval_X]
    rfl

theorem inverse [CharP k 2130706433] {Z₀ : Polynomial k} (hz : Z₀ ≠ 0) :
    ∃ y : Coord → MvPolynomial Coord E, (∀ i,y i ∈ idealOfVars Coord E) ∧
      arc (fun i => CE (point E Z₀ i)) y = XE := by
  refine undo_arc ?_ ?_ (six_unit ((CE).comp ν)) ?_
  · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
  · have hh : (2:k) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
  exact fun i => Ideal.subset_span ⟨i,rfl⟩

end FS16Aster71.Contact
end
end

/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def TiltBound (g h : ℕ) (F : Form k) :=
  ∀ x : Shape, (F.coeff x).natDegree ≤ h + g*x.degree

variable {g : ℕ}

theorem TiltBound.mono (hf : TiltBound g h F) (hh : h ≤ m) :
    TiltBound g m F := fun x => (hf x).trans (Nat.add_le_add_right hh _)

theorem TiltBound.add (hf : TiltBound g h F) (ht : TiltBound g h G) :
    TiltBound g h (F+G) := by
  intro x
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)

theorem TiltBound.mul (hf : TiltBound g h F) (ht : TiltBound g m G) :
    TiltBound g (h+m) (F*G) := by
  intro x
  rw [MvPolynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ hij
  have he : i+j=x := mem_antidiagonal.mp hij
  subst x
  rw [map_add,mul_add]
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))

theorem TiltBound.const {P : Polynomial k} (hp : P.natDegree ≤ h) (g : ℕ) :
    TiltBound g h (cc P) := by
  intro x
  rw [MvPolynomial.coeff_C]
  split
  · exact hp.trans (Nat.le_add_right ..)
  simp

theorem TiltBound.num (g r : ℕ) : TiltBound g 0 (r : Form k) := by
  simpa only [map_natCast] using TiltBound.const
    (P:=Polynomial.C (r:k)) (show (Polynomial.C (r:k)).natDegree ≤ 0 by simp) g

theorem TiltBound.pow (hf : TiltBound g h F) (n : ℕ) :
    TiltBound g (h*n) (F^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_zero,Nat.cast_one] using TiltBound.num (k:=k) g 1
  | succ n ih =>
    rw [pow_succ,mul_add,mul_one]
    exact ih.mul hf

theorem TiltBound.sum {ι : Type} {s : Finset ι} {f : ι → Form k}
    (hf : ∀ i ∈ s, TiltBound g h (f i)) :
    TiltBound g h (∑ i ∈ s,f i) := by
  intro x
  rw [MvPolynomial.coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun i hi => hf i hi x

theorem TiltBound.coord {P : Polynomial k} (hp : P.natDegree ≤ h+g) (i : Coord) :
    TiltBound g h (xx i*cc P) := by
  intro x
  rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  split
  · rename_i he
    rw [←he,mul_one,Finsupp.degree_single,mul_one]
    exact hp
  simp

end FS16Aster71.Contact
end
end

/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {P Z₀ : Polynomial k}

theorem state_deg (hp : P.natDegree ≤ d) (i : Coord) : (state P i).natDegree ≤ d := by
  have ht {Q : Polynomial k} (hq : Q.natDegree ≤ d) :
      (Polynomial.derivative Q).natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
  fin_cases i
  · exact hp
  · exact ht hp
  · exact ht (ht hp)
  · exact ht (ht (ht hp))

theorem TiltBound.scale (hf : TiltBound g h F) (m : ℕ) :
    TiltBound g h ((m:Form k)*F) := by
  simpa only [zero_add] using (TiltBound.num g m).mul hf

theorem perturb_height (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g) (i : Coord) :
    TiltBound g d (perturb P Z₀ i) := by
  have hl (i j : Coord) := TiltBound.coord (state_deg hz j) i
  rw [perturb,Pi.add_apply,arc_eq]
  apply (TiltBound.const (state_deg hp i) _).add
  fin_cases i
  · exact hl 0 0
  · exact (hl 0 1).add (hl 1 0)
  · simp only [mul_assoc]
    exact_mod_cast
      ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
  · simp only [mul_assoc]
    exact_mod_cast
      (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)

theorem perturb_total (hp : P.natDegree ≤ d) (hz : Z₀.natDegree ≤ d+g)
    (hf : altitude d F ≤ h) : TiltBound g h (aeval (perturb P Z₀) F) := by
  have ht := perturb_height hp hz
  rw [F.as_sum,map_sum]
  refine TiltBound.sum fun x hx => ?_
  have he := altitude_iff.mp hf x hx
  rw [deg_eq,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
  rw [mono_eq]
  simp only [map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
  exact (((((TiltBound.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
    ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he

end FS16Aster71.Contact
end
end

/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {g : ℕ} {P : Polynomial k} {J : Finset ι}

theorem packet_dvd (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (x : Shape) :
    (locator pin J)^m ∣ F.coeff x := by
  rw [locator,←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
  intro i hi
  have he := hF i hi
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at he
  exact he x

theorem packet_zero (hi : Function.Injective pin)
    (hF : ∀ i ∈ J, lineX (pin i)^m ∣ F) (ht : TiltBound g h F)
    (hx : h+g*x.degree < J.card*m) : F.coeff x = 0 := by
  by_contra he
  have hh := Polynomial.natDegree_le_of_dvd (packet_dvd hi hF x) he
  rw [Polynomial.natDegree_pow,locator_degree,mul_comm] at hh
  exact hx.not_ge (hh.trans (ht x))

theorem perturb_zero [CharP k 2130706433] (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F ≤ h) (ha : accepts pin msg m F)
    (hx : h+g*x.degree < J.card*m) :
    (aeval (perturb P (locator pin J)) F).coeff x = 0 := by
  refine packet_zero hi (fun i hj => perturb_pass (hits i hj)
    ((locator_eval pin J hi i).mpr hj) (ha i)) ?_ hx
  exact perturb_total hp (by rw [locator_degree,hz]) hf

end FS16Aster71.Contact
end
end

/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433] {g : ℕ} {P Z₀ : Polynomial k} {J : Finset ι}

theorem order_of_perturb (hz : Z₀ ≠ 0)
    (hf : ∀ x : Shape,x.degree < n → (aeval (perturb P Z₀) F).coeff x = 0) :
    toE F ∈ thick (point E P) n := by
  obtain ⟨y,hy,he⟩ := inverse (E:=E) hz
  change around (point E P) (toE F) ∈ idealOfVars Coord E ^ n
  rw [←arrange y he]
  refine map_origin (F:=aeval y) (fun i => by rw [aeval_X];exact hy i) ?_
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [coeff_map,hf x hx,map_zero]

theorem order_at (hi : Function.Injective pin)
    (hp : P.natDegree ≤ d) (hz : J.card = d+g) (hits : ∀ i ∈ J,P.eval (pin i) = msg i)
    (hf : altitude d F + g*j < m*J.card) (ha : accepts pin msg m F) :
    toE F ∈ thick (point E P) (j+1) := by
  refine order_of_perturb (locator_ne pin J) fun x hx =>
    perturb_zero hi hp hz hits le_rfl ha ?_
  rw [mul_comm J.card]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf

end FS16Aster71.Contact
end
end

end
end
