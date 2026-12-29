import ProximityPrize.SubmissionLower.SlopeGeometry
import ProximityPrize.SubmissionLower.Newton107
import ProximityPrize.SubmissionLower.BevelRate
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.SlopeTrim.PairOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
variable {a b w z p q t y i j n g l : ℕ}

def drop3 (i : ℤ) := i*(i+1)*(i+2)

theorem drop3_diff (v : ℕ) :
    drop3 (v:ℤ) - drop3 (↑(v-1:ℕ):ℤ) = 3*(v:ℤ)*(v+1) := by
  cases v <;> simp only [drop3,Nat.succ_sub_one] <;> push_cast <;> ring

theorem sum_drop (m v : ℕ) (hv : v ≤ m+1) :
    6*(↑(∑ s ∈ range (m+1),(v-s)):ℤ) = drop3 v-drop3 (↑(v-1:ℕ):ℤ) := by
  rw [drop3_diff]
  have h := twice_omit m v
  rw [min_eq_right hv] at h
  have hs := sum_range_reflect (fun i => v-i) (m+1)
  simp only [Nat.add_sub_cancel] at hs
  rw [hs,show 2*v+1-v=v+1 by omega] at h
  have hh := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
  linear_combination 3*hh

theorem tower (m v n : ℕ) (hv : v≤m+1) :
    6*(↑(∑ d ∈ range n,∑ s ∈ range (m-d+1),(v-d-s)):ℤ) =
    drop3 v-drop3 (↑(v-n:ℕ):ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih,sum_drop _ _ (by omega),Nat.sub_sub]
    ring

def axis (c d : ℕ) := c+d
theorem removed (hz : w≤z) (hp : w≤p) (hy : 2*y≤w)
    (hq : q≤t) (ht : 2*(t-q)≤w) :
    6*(↑(∑ x ∈ sourceCells w z p axis q t,cellLoss y x):ℤ) =
      drop3 (↑(y-(t-q):ℕ):ℤ)-drop3 (↑(y-2*(t-q)-1:ℕ):ℤ) := by
  let r := t-q
  have hs : (∑ x ∈ sourceCells w z p axis q t,cellLoss y x) =
      ∑ d ∈ range (r+1),∑ s ∈ range (w-2*r-d+1),(y-r-d-s) := by
    by_cases hm : r≤w-2*r
    · symm
      rw [sum_sigma']
      refine sum_bij' (fun x _ => (w-2*r-x.1-x.2,r-x.1,x.1,x.2))
        (fun x _ => ⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d,s⟩ hx
        simp only [mem_sigma,mem_range] at hx
        rw [sourceCells_mem]
        simp only [axis]
        unfold r at *
        omega
      · rintro ⟨b,c,d,s⟩ hx
        rw [sourceCells_mem] at hx
        unfold axis at hx
        simp only [mem_sigma,mem_range,r]
        omega
      · rintro ⟨d,s⟩ _
        rfl
      · rintro ⟨b,c,d,s⟩ hx
        rw [sourceCells_mem] at hx
        unfold axis at hx
        simp only [Prod.mk.injEq,true_and,and_true,r]
        omega
      · rintro ⟨d,s⟩ hx
        simp only [mem_sigma,mem_range] at hx
        dsimp only [cellLoss]
        omega
    let nn := w-2*r+1
    have hx : (∑ d ∈ range (r+1),∑ s ∈ range (w-2*r-d+1),(y-r-d-s)) =
        ∑ d ∈ range nn,∑ s ∈ range (w-2*r-d+1),(y-r-d-s) := by
      symm
      apply sum_subset (range_mono (by unfold nn;omega))
      intro d hd hn
      simp only [mem_range,nn] at hd hn
      exact sum_eq_zero fun s _ => by omega
    rw [hx]
    symm
    rw [sum_sigma']
    refine sum_bij' (fun x _ => (w-2*r-x.1-x.2,r-x.1,x.1,x.2))
      (fun x _ => ⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,s⟩ hx
      simp only [mem_sigma,mem_range,nn] at hx
      rw [sourceCells_mem]
      simp only [axis]
      unfold r at *
      omega
    · rintro ⟨b,c,d,s⟩ hx
      rw [sourceCells_mem] at hx
      unfold axis at hx
      simp only [mem_sigma,mem_range,nn,r]
      omega
    · rintro ⟨d,s⟩ _
      rfl
    · rintro ⟨b,c,d,s⟩ hx
      rw [sourceCells_mem] at hx
      unfold axis at hx
      simp only [Prod.mk.injEq,true_and,and_true,r]
      omega
    · rintro ⟨d,s⟩ hx
      simp only [mem_sigma,mem_range,nn] at hx
      dsimp only [cellLoss]
      omega
  rw [hs,tower _ _ _ (by unfold r;omega),show y-r-(r+1)=y-2*(t-q)-1 by unfold r;omega]

def clear (a w y q t : ℕ) : ℤ :=
  let r := t-q
  if q≤t ∧ 2*r≤w then
    DoubleCut.integrated (w-2*r:ℕ) (a-r:ℕ) (min (w-2*r) r+1:ℕ) -
    drop3 (↑(y-r:ℕ):ℤ)+drop3 (↑(y-2*r-1:ℕ):ℤ) else 0

theorem clear_eq (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w) (hz : w≤z) (hp : w≤p) (q t : ℕ) :
    clear a w y q t = 6*((row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag q t).card:ℤ) := by
  have hmark (i j c d : ℕ) : Finsupp.weight DoubleCut.tag (vec i j c d)=axis c d := by
    rw [DoubleCut.tag_eq]
    rfl
  have hb : bareRow a w z p DoubleCut.tag q t=DoubleCut.rowC a w z p 2 (2*q) (2*t) := by
    ext x
    simp only [bareRow,DoubleCut.rowC,mem_filter,DoubleCut.mark_eq,ite_true,DoubleCut.tag_eq]
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by omega⟩
  have hl : ∑ x ∈ sourceCells w z p axis q t,cellLoss y x ≤ (bareRow a w z p DoubleCut.tag q t).card := by
    rw [←removedRow_eq ha hy hmark]
    exact card_le_card (filter_subset ..)
  rw [row_slope_sub ha hy hmark,Nat.cast_sub hl,mul_sub]
  dsimp only [clear]
  split
  next hc =>
    have bare : 6*((bareRow a w z p DoubleCut.tag q t).card:ℤ) =
        DoubleCut.integrated (w-2*(t-q):ℕ) (a-(t-q):ℕ) (min (w-2*(t-q)) (t-q)+1:ℕ) := by
      rw [hb,DoubleCut.volume_eq ha (Or.inl rfl)]
      change clearRow a w z p 2 (2*q) (2*t) = _
      rw [two_formula ha (by omega) (by omega) (by omega) (by omega)]
      unfold DoubleCut.choices
      rw [show 2*t-2*q=2*(t-q) by omega,show 2*(t-q)/2=t-q by omega,
        min_eq_right (by omega : t-q≤z)]
    rw [bare,removed hz hp hY hc.1 hc.2]
    ring
  next hc =>
    have he : bareRow a w z p DoubleCut.tag q t=∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      simp only [bareRow,mem_filter,Hinge.inside,ord_eq,DoubleCut.tag_eq] at hx
      omega
    rw [he,card_empty] at hl ⊢
    rw [Nat.eq_zero_of_le_zero hl]
    simp

def bounds (w y q i j : ℕ) :=
  decide (j≤q ∨ 2*(i-q)>w ∨ (q≤ i ∧ 2*j≤2*q+w+2 ∧
      (3*j≤3*q+w+3 ∨ w+3*q≤3*i) ∧
      (j≤q+y ∨ q+y≤ i) ∧ (2*j≤2*q+y+1 ∨ y+2*q≤2*i+1)))

theorem polyDrop {f : ℕ → ℕ} (hf : LinearOn n f) :
    Cubic n (fun k => drop3 (f k:ℤ)) := by
  have h := hf.fits
  exact ((h.mul (h.add (fixed 1))).mul (h.add (fixed 2))).cubic

theorem series (ha : w≤a) (hc : bounds w y q i j=true) : Series (clear a w y q) 1 i j := by
  intro r hr
  obtain rfl : r=0 := by omega
  let n := many (j-i) 1 0
  have reach (k : ℕ) (hk : k<n) : i+k<j := by
    have := (within (by decide : 0<1) (by decide : 0<1)).mp hk
    omega
  rw [bounds,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,h₃,h₄,h₅⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [clear,show ¬q≤ i+k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [clear,show ¬2*(i+k-q)≤w by omega]
  let f := fun k => i+k-q
  have hA : LinearOn n (fun k => w-2*f k) := by
    refine ⟨↑(w-2*(i-q)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have hB : LinearOn n (fun k => a-f k) := by
    refine ⟨↑(a-(i-q)),-1,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have hC : LinearOn n (fun k => min (w-2*f k) (f k)+1) := by
    rcases h₃ with h₃|h₃
    · refine ⟨↑(i-q+1),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    · refine ⟨↑(w-2*(i-q)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
  have hD : LinearOn n (fun k => y-f k) := by
    rcases h₄ with h₄|h₄
    · refine ⟨↑(y-(i-q)),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    exact ⟨0,0,fun k _ => by dsimp only [f];omega⟩
  have hE : LinearOn n (fun k => y-2*f k-1) := by
    rcases h₅ with h₅|h₅
    · refine ⟨↑(y-2*(i-q)-1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    exact ⟨0,0,fun k _ => by dsimp only [f];omega⟩
  refine ((hA.integrate hB hC).sub ((polyDrop hD).sub (polyDrop hE))).congr fun k hk => ?_
  have := reach k hk
  simp only [clear,f,Nat.add_zero,one_mul,if_pos (by omega : q≤ i+k ∧ 2*(i+k-q)≤w)]
  ring

def addBreak (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::addBreak x ys

def sorted : List ℕ → List ℕ
  | [] => []
  | x::xs => addBreak x (sorted xs)

def edges (w y q : ℕ) := [q,q+w/3+1,q+w/2+1,q+y,q+(y+1)/2]
def plan (a w b y g : ℕ) : RowPlan where
  eval := fun t => clear a w y 0 t - clear (a-b) (w-6) (y+g-6) 2 t
  stride := 1
  valid := fun i j => bounds w y 0 i j && bounds (w-6) (y+g-6) 2 i j
  breaks := sorted (edges w y 0 ++ edges (w-6) (y+g-6) 2)

theorem sound {z' p' : ℕ}
    (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w) (hz : w≤z) (hp : w≤p)
    (ha' : w-6≤a-b) (hy' : y+g-6≤a-b-(w-6)) (hY' : 2*(y+g-6)≤w-6)
    (hz' : w-6≤z') (hp' : w-6≤p')
    (h : ∀ t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2 t).card ≤
      (row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag 0 t).card) :
    (plan a w b y g).Sound
      (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2) := by
  refine ⟨Nat.succ_pos 0,?_,?_⟩
  · intro t
    simp only [plan,increment,Nat.cast_sub (h t),clear_eq ha hy hY hz hp,
      clear_eq ha' hy' hY' hz' hp',mul_sub]
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (series ha hj.1).sub (series ha' hj.2)
end Aster71.SlopeTrim.PairOrder
end
