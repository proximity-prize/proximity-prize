import ProximityPrize.SubmissionLower.Jet4_Low77Slices

set_option Elab.async false

namespace Koala6977.Low.Bank
open Finset Koala6977.Low.Sums

def poly6 (B J E M : ℤ) : ℤ :=
  let n := E-M
  6*M*B+3*M*(M-1)*(B-1)-M*(M-1)*(2*M-1) +
    (6*n*(B-M)*(J-M)-3*n*(n-1)*(B+J-2*M)+n*(n-1)*(2*n-1))

theorem flat6_poly (b j : Nat) :
    let B := 32161-(b:ℤ)
    let J := 13921-(j:ℤ)
    let E := min B J
    flat6 b j = if E≤0 then 0 else poly6 B J E (min E ((J+1)/2)) := by
  dsimp only
  by_cases h : min (32161-(b:ℤ)) (13921-(j:ℤ)) ≤ 0
  · rw [if_pos h]
    have he : flatEnd b j=0 := by unfold flatEnd;omega
    simp [flat6,he,prodSum6]
  · rw [if_neg h]
    have he : ((flatEnd b j : ℕ):ℤ) = min (32161-(b:ℤ)) (13921-(j:ℤ)) := by unfold flatEnd;omega
    have hm : ((midSlice j : ℕ):ℤ) = (13921-(j:ℤ)+1)/2 := by unfold midSlice;omega
    let m := min (flatEnd b j) (midSlice j)
    have hm' : (m:ℤ) = min (min (32161-(b:ℤ)) (13921-(j:ℤ))) ((13921-(j:ℤ)+1)/2) := by
      dsimp [m];omega
    have hn : ((flatEnd b j-m : Nat):ℤ) = (flatEnd b j:ℤ)-m := by dsimp [m];omega
    change prodSum6 (xLine true 0 b) (zLine true j) 0 m +
      prodSum6 (xLine true 0 b) (zLine false j) m (flatEnd b j-m) = _
    simp only [prodSum6,xLine,zLine,ite_true,Bool.false_eq_true,ite_false,Line.atN,Int.natCast_zero,hn,he,hm']
    unfold poly6
    ring

structure Aff where
  a : Int
  d : Int
deriving Inhabited
def Aff.val (a : Aff) (x : Int) := a.a+a.d*x

def Aff.leEnds (a b : Aff) (lo hi : Nat) : Bool := a.val lo≤b.val lo && a.val hi≤b.val hi

theorem Aff.le_inside {a b : Aff} {lo hi x : Nat} (h : a.leEnds b lo hi=true) (hl : lo≤x) (hh : x≤hi) :
    a.val x≤b.val x := by
  simp only [Aff.leEnds,Bool.and_eq_true,Aff.val,decide_eq_true_eq] at h ⊢
  by_cases hd : a.d≤b.d
  · have dp := mul_le_mul_of_nonneg_right hd (show 0≤(x:ℤ)-lo by omega)
    have h₀ := of_decide_eq_true h.1
    nlinarith only [h₀,dp]
  · have dp := mul_le_mul_of_nonneg_right (le_of_not_ge hd) (show 0≤(hi:ℤ)-x by omega)
    have h₁ := of_decide_eq_true h.2
    nlinarith only [h₁,dp]

def axisB (b r p : Nat) : Aff := ⟨32161-((r:ℤ)*b+(1-(b:ℤ))*p),2*((b:ℤ)-1)⟩
def axisJ (j r p : Nat) : Aff := ⟨13921-((r:ℤ)*j+(3-(j:ℤ))*p),2*((j:ℤ)-3)⟩
def axisM (J : Aff) : Aff := ⟨(J.a+1)/2,J.d/2⟩

theorem axis_eval (b j r p q : Nat) (ht : 2*q+p≤r) :
    let t := 2*q+p
    (axisB b r p).val q = 32161-((t+(r-t)*b:Nat):ℤ) ∧
    (axisJ j r p).val q = 13921-((3*t+(r-t)*j:Nat):ℤ) ∧
    (axisM (axisJ j r p)).val q = ((axisJ j r p).val q+1)/2 := by
  dsimp only [axisB,axisJ,axisM,Aff.val]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat]
  push_cast
  constructor
  · ring
  constructor
  · ring
  · have hd : 2*((j:ℤ)-3)/2=(j:ℤ)-3 := by omega
    rw [hd]
    set a := 13921-((r:ℤ)*j+(3-(j:ℤ))*p)
    have e : a+2*((j:ℤ)-3)*q+1 = (a+1)+((j:ℤ)-3)*q*2 := by ring
    rw [e,Int.add_mul_ediv_right _ _ (by decide : (2:ℤ)≠0)]

/-- Scaled summation of a cubic from its first four integer values. -/
def quad24 (f : ℤ → ℤ) (l : ℤ) (n : Nat) : ℤ :=
  let k : ℤ := n
  let a := f l
  let b := f (l+1)
  let c := f (l+2)
  let d := f (l+3)
  k*(24*a+(k-1)*(12*(b-a)+(k-2)*(4*(c-2*b+a)+(k-3)*(d-3*c+3*b-a))))

theorem quad24_sum (B J E M : Aff) (l n : Nat) :
    quad24 (fun x=>poly6 (B.val x) (J.val x) (E.val x) (M.val x)) l n =
      24*∑ i ∈ range n, poly6 (B.val (l+i)) (J.val (l+i)) (E.val (l+i)) (M.val (l+i)) := by
  let f x := poly6 (B.val x) (J.val x) (E.val x) (M.val x)
  change quad24 f l n=24*∑ i ∈ range n,f ((l:ℤ)+i)
  induction n with
  | zero => simp [quad24]
  | succ n ih =>
    rw [sum_range_succ,mul_add,←ih]
    unfold quad24 f poly6 Aff.val
    push_cast
    ring

structure Piece where
  stop : Nat
  mode : Nat
deriving Inhabited

def axes (B J M : Aff) (mode : Nat) : Aff × Aff :=
  let e := if mode<4 then B else J
  (e, if mode%2=0 then e else M)

def guards (B J M : Aff) (mode lo hi : Nat) : Bool :=
  let zero : Aff := ⟨0,0⟩
  if mode=0 then B.leEnds zero lo hi else if mode=1 then J.leEnds zero lo hi else
  let e := (axes B J M mode).1
  zero.leEnds e lo hi && (if mode<4 then B.leEnds J lo hi else J.leEnds B lo hi) &&
    (if mode%2=0 then e.leEnds M lo hi else M.leEnds e lo hi)

def pieceSum (B J M : Aff) (lo : Nat) (p : Piece) : ℤ :=
  if p.mode<2 then 0 else
  let (e,m) := axes B J M p.mode
  quad24 (fun x=>poly6 (B.val x) (J.val x) (e.val x) (m.val x)) lo (p.stop-lo)

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank
open Finset Koala6977.Low.Sums

def primitiveAt (j b r t : Nat) := flat6 (t+(r-t)*b) (3*t+(r-t)*j)

theorem guarded_value {b j r p lo hi q mode : Nat} (ht : 2*q+p≤r) (hl : lo≤q) (hh : q≤hi)
    (hg : guards (axisB b r p) (axisJ j r p) (axisM (axisJ j r p)) mode lo hi = true) :
    let B := axisB b r p
    let J := axisJ j r p
    let M := axisM J
    let (e,m) := axes B J M mode
    primitiveAt j b r (2*q+p) = if mode<2 then 0 else poly6 (B.val q) (J.val q) (e.val q) (m.val q) := by
  set B := axisB b r p
  set J := axisJ j r p
  set M := axisM J
  let zero : Aff := ⟨0,0⟩
  obtain ⟨hb,hj,hm⟩ := axis_eval b j r p q ht
  change B.val q = _ at hb
  change J.val q = _ at hj
  change M.val q = (J.val q+1)/2 at hm
  simp only [primitiveAt,flat6_poly,←hb,←hj,←hm]
  change (if min (B.val q) (J.val q)≤0 then 0 else _) = _
  have line {a b : Aff} (h : a.leEnds b lo hi=true) : a.val q≤b.val q := Aff.le_inside h hl hh
  by_cases h0 : mode=0
  · have hB : B.val q≤0 := by simpa [zero,Aff.val] using line (by simpa [guards,h0,zero] using hg : B.leEnds zero lo hi=true)
    simp [h0,show min (B.val q) (J.val q)≤0 from (min_le_left _ _).trans hB]
  by_cases h1 : mode=1
  · have hJ : J.val q≤0 := by simpa [zero,Aff.val] using line (by simpa [guards,h1,zero] using hg : J.leEnds zero lo hi=true)
    simp [h1,show min (B.val q) (J.val q)≤0 from (min_le_right _ _).trans hJ]
  set e := (axes B J M mode).1
  set m := (axes B J M mode).2
  simp only [guards,h0,h1,ite_false,Bool.and_eq_true] at hg
  have hn : 0≤e.val q := by simpa [Aff.val,e] using line hg.1.1
  have he : min (B.val q) (J.val q) = e.val q := by
    by_cases hc : mode<4
    · have := line (by simpa [hc] using hg.1.2 : B.leEnds J lo hi=true)
      simp [e,axes,hc,min_eq_left this]
    · have := line (by simpa [hc] using hg.1.2 : J.leEnds B lo hi=true)
      simp [e,axes,hc,min_eq_right this]
  have hem : min (e.val q) (M.val q) = m.val q := by
    by_cases hc : mode%2=0
    · have hh' : e.val q≤M.val q := line (by simpa [hc,e] using hg.2 : e.leEnds M lo hi=true)
      rw [min_eq_left hh'];change _ = (if mode%2=0 then e else M).val q;rw [if_pos hc]
    · have hh' : M.val q≤e.val q := line (by simpa [hc,e] using hg.2 : M.leEnds e lo hi=true)
      rw [min_eq_right hh'];change _ = (if mode%2=0 then e else M).val q;rw [if_neg hc]
  rw [he]
  change (if e.val q≤0 then 0 else _) = if mode<2 then 0 else poly6 (B.val q) (J.val q) (e.val q) (m.val q)
  simp only [if_neg (by omega : ¬mode<2),hem]
  split_ifs with he0
  · have heq : e.val q=0 := by omega
    have hmnonneg : 0≤M.val q := by
      rw [hm]; have heJ := min_le_right (B.val q) (J.val q);rw [he] at heJ;omega
    have heq' : m.val q=0 := by rw [←hem,heq,min_eq_left hmnonneg]
    simp [heq,heq',poly6]
  · rfl

theorem piece_sum {b j r p lo : Nat} {z : Piece} (hne : lo<z.stop) (hr : 2*(z.stop-1)+p≤r)
    (hg : guards (axisB b r p) (axisJ j r p) (axisM (axisJ j r p)) z.mode lo (z.stop-1)=true) :
    pieceSum (axisB b r p) (axisJ j r p) (axisM (axisJ j r p)) lo z =
      24*(∑ q ∈ Ico lo z.stop, primitiveAt j b r (2*q+p)) := by
  let B := axisB b r p
  let J := axisJ j r p
  let M := axisM J
  let e := (axes B J M z.mode).1
  let m := (axes B J M z.mode).2
  let f x := poly6 (B.val x) (J.val x) (e.val x) (m.val x)
  have eq (q : Nat) (h : q ∈ Ico lo z.stop) :
      primitiveAt j b r (2*q+p) = if z.mode<2 then 0 else f q := by
    have hx := mem_Ico.mp h
    exact guarded_value (by omega) hx.1 (by omega) hg
  rw [sum_congr rfl eq]
  by_cases h : z.mode<2
  · simp [pieceSum,h]
  · simp only [h,ite_false,sum_Ico_eq_sum_range,pieceSum]
    exact quad24_sum B J e m lo (z.stop-lo)

def partitionOK (B J M : Aff) (last : Nat) : Nat → List Piece → Bool
  | lo,[] => lo==last
  | lo,z::zs => lo<z.stop && z.stop≤last && guards B J M z.mode lo (z.stop-1) && partitionOK B J M last z.stop zs

def partitionFee (B J M : Aff) : Nat → List Piece → Int
  | _,[] => 0
  | lo,z::zs => pieceSum B J M lo z + partitionFee B J M z.stop zs

theorem partition_sound (b j r p last : Nat) (hr : 2*(last-1)+p≤r)
    (xs : List Piece) (lo : Nat)
    (hc : partitionOK (axisB b r p) (axisJ j r p) (axisM (axisJ j r p)) last lo xs=true) :
    partitionFee (axisB b r p) (axisJ j r p) (axisM (axisJ j r p)) lo xs =
      24*(∑ q ∈ Ico lo last, primitiveAt j b r (2*q+p)) := by
  induction xs generalizing lo with
  | nil => simp only [partitionOK,beq_iff_eq] at hc; simp [hc,partitionFee]
  | cons z zs ih =>
    simp only [partitionOK,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [partitionFee,piece_sum hc.1.1.1 (by omega) hc.1.2,ih _ hc.2,
      ←mul_add,sum_Ico_consecutive _ hc.1.1.1.le hc.1.1.2]

theorem parity_split (f : Nat → Int) (r : Nat) :
    (∑ t ∈ range r, f t) = (∑ q ∈ range ((r+1)/2), f (2*q)) + ∑ q ∈ range (r/2), f (2*q+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    by_cases he : r%2=0
    · have e1 : (r+1+1)/2 = (r+1)/2+1 := by omega
      have e2 : (r+1)/2=r/2 := by omega
      rw [show r.succ+1=r+1+1 by omega,e1,sum_range_succ,e2,show 2*(r/2)=r by omega]
      ring
    · have e1 : (r+1+1)/2 = (r+1)/2 := by omega
      have e2 : (r+1)/2=r/2+1 := by omega
      change _ = (∑ q ∈ range ((r+1+1)/2), f (2*q)) + ∑ q ∈ range ((r+1)/2), f (2*q+1)
      rw [e1]
      conv_rhs => rhs; rw [e2,sum_range_succ,show 2*(r/2)+1=r by omega]
      ring

end Koala6977.Low.Bank
namespace Koala6977.Low.Bank
open Finset

def FlatReceipt (b j r tail : Nat) (even odd : List Piece) (fee : Nat) : Bool :=
  let ok (p n : Nat) (xs : List Piece) :=
    let B := axisB b r p
    let J := axisJ j r p
    partitionOK B J (axisM J) n 0 xs
  let amount (p : Nat) (xs : List Piece) :=
    let B := axisB b r p
    let J := axisJ j r p
    partitionFee B J (axisM J) 0 xs
  1≤r && r≤4321 && ok 0 ((r+1)/2) even && ok 1 (r/2) odd &&
    144*(tail:ℤ)+amount 0 even+amount 1 odd ≤ 144*(fee:ℤ)

theorem flat_receipt_sound {b j r tail fee : Nat} {even odd : List Piece}
    (htail : (∑ t ∈ Ico r 4321,fullSlice t)≤tail) (hc : FlatReceipt b j r tail even odd fee=true) :
    (∑ t : Fin 4321,twoCol b j r t)≤fee := by
  simp only [FlatReceipt,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr,hr'⟩,h0⟩,h1⟩,hc⟩ := hc
  have a := partition_sound b j r 0 ((r+1)/2) (by omega) even 0 h0
  have d := partition_sound b j r 1 (r/2) (by omega) odd 0 h1
  rw [a,d] at hc
  simp only [Nat.Ico_zero_eq_range,Nat.add_zero] at hc
  have pp := parity_split (primitiveAt j b r) r
  have hh : 144*(tail:ℤ)+24*(∑ t ∈ range r,primitiveAt j b r t) ≤144*(fee:ℤ) := by
    rw [pp];omega
  have hpoly (t : Nat) : primitiveAt j b r t = 6*(flatCount (t+(r-t)*b) (3*t+(r-t)*j) : ℤ) := flat6_eq _ _
  rw [sum_congr rfl (fun t _ => hpoly t),←Finset.mul_sum] at hh
  have cost : tail+(∑ t ∈ range r,flatCount (t+(r-t)*b) (3*t+(r-t)*j))≤fee := by
    exact_mod_cast (by omega : (tail:ℤ)+(∑ t ∈ range r, (flatCount (t+(r-t)*b) (3*t+(r-t)*j):ℤ))≤fee)
  have hlow : (∑ t ∈ range r,twoCol b j r t) ≤ ∑ t ∈ range r,flatCount (t+(r-t)*b) (3*t+(r-t)*j) := by
    apply sum_le_sum
    intro t ht
    exact (min_le_left _ _).trans (countSlice_le_flat le_rfl le_rfl)
  have hrest : (∑ t ∈ Ico r 4321,twoCol b j r t) = ∑ t ∈ Ico r 4321,fullSlice t := by
    apply sum_congr rfl
    intro t ht
    simp [twoCol,fullSlice,Nat.sub_eq_zero_of_le (mem_Ico.mp ht).1]
  rw [Fin.sum_univ_eq_sum_range,←sum_range_add_sum_Ico (twoCol b j r) hr',hrest]
  omega

def tailSteps (tab : Nat → Nat) (r : Nat) := decide (tab (r+1)+exactSlice r r r (3*r) = tab r)

theorem tail_sound (tab : Nat → Nat) (start : tab 0 = 1911342284634230) {n : Nat} (hn : n≤4321)
    (step : ∀ r, r<n → tailSteps tab r=true) :
    (∑ t ∈ Ico n 4321, fullSlice t) = tab n := by
  have H (i : Nat) (hi : i≤n) : (∑ t ∈ Ico i 4321, fullSlice t) = tab i := by
    induction i with
    | zero => simpa [start] using full_card
    | succ i ih =>
      have h := step i (by omega)
      simp only [tailSteps,decide_eq_true_eq,exactSlice_eq] at h
      change tab (i+1)+fullSlice i = tab i at h
      have hp := ih (by omega)
      rw [sum_eq_sum_Ico_succ_bot (f:=fullSlice) (show i<4321 by omega)] at hp
      omega
  exact H n le_rfl

end Koala6977.Low.Bank
