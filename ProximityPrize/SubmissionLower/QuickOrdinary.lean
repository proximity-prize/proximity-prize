import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def naturalRule (n a b c d e : ℕ) : ℕ :=
  let g := n*(n-1)
  let h := g*(n-2)
  let l := h*(n-3)
  let m := l*(n-4)
  (120*n*a+60*g*b+20*h*(c+a)+5*l*(d+3*b)+m*(e+6*c+a)) -
    (60*g*a+20*h*(2*b)+5*l*(3*c+a)+m*(4*d+4*b))

def naturalPanel (f : ℕ → ℕ) (n : ℕ) :=
  naturalRule n (f 0) (f 1) (f 2) (f 3) (f 4)

def foldGrid (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => foldGrid f k + f k

def naturalPlain (a w q t : ℕ) :=
  if q ≤ t then
    let z := t-q
    3*((w+1-z)*num z*(2*a+1+z%2+num z-w))
  else 0

def paidRows (a w b u q t : ℕ) :=
  naturalPlain a w 0 t - naturalPlain (a-b) (w-u) q t

theorem naturalRule_eq (n a b c d e : ℕ) :
    naturalRule n a b c d e = (newtonSum n a b c d e).toNat := by
  unfold naturalRule newtonSum
  have sub (p q : ℕ) : p-q=((p:ℤ)-q).toNat := by omega
  rw [sub]
  apply congrArg Int.toNat
  by_cases hn : 4 ≤ n
  · push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub hn]
    ring
  interval_cases n <;> norm_num <;> ring

theorem panel_upper {f : ℕ → ℤ} {F : ℕ → ℕ}
    (he : ∀ k<n, f k=F k) : quadrature f n ≤ naturalPanel F n := by
  rw [naturalPanel,naturalRule_eq]
  suffices h : quadrature f n = newtonSum n (F 0) (F 1) (F 2) (F 3) (F 4) by
    rw [h]
    exact Int.self_le_toNat _
  unfold quadrature
  by_cases hn : 4 < n
  · rw [he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 hn]
  interval_cases n <;> norm_num [newtonSum] <;>
    (try rw [he 0 (by decide)]) <;> (try rw [he 1 (by decide)]) <;>
    (try rw [he 2 (by decide)]) <;> (try rw [he 3 (by decide)]) <;> ring

theorem foldGrid_eq (f : ℕ → ℕ) (n : ℕ) : foldGrid f n = ∑ k ∈ range n,f k := by
  induction n with
  | zero => simp [foldGrid]
  | succ n ih => rw [foldGrid,ih,sum_range_succ]

theorem paidRows_clear (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : q ≤ u) (hf : ∃ c d : ℕ,2*c+3*d=q ∧ c+d ≤ b) (t : ℕ) :
    (ordinaryPlan a w b u q).eval t = (paidRows a w b u q t : ℤ) := by
  have hn : 0 ≤ (ordinaryPlan a w b u q).eval t := by
    rw [(ordinaryPlan_sound ha ht hb hu hq hf).clear]
    positivity
  have aux (a w q t : ℕ) : plainEval a w q t = (naturalPlain a w q t:ℤ) := by
    unfold plainEval naturalPlain
    split <;> simp
  simp only [ordinaryPlan,paidRows,aux] at hn ⊢
  omega

namespace RowPlan
variable {F : ℕ → ℕ} {P : RowPlan} {g : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}

def cheapLeaf (P : RowPlan) (F : ℕ → ℕ) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  (foldGrid (fun r => naturalPanel (fun k =>
    let t := i+r+P.stride*k
    F t*((A.toNat+B.toNat*t)-(-A).toNat)) (many (j-i) P.stride r)) P.stride) / (720*d)

variable {R : ℕ → ℕ}
theorem cheapLeaf_sound (h : P.Sound g) (he : ∀ t, P.eval t = (F t:ℤ))
    (hc : P.valid i j=true) (hd : 0<d) (hb : 0≤B)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ P.cheapLeaf F i j A B d := by
  refine (leaf_sound h hc hd ht).trans ?_
  unfold leaf cheapLeaf
  apply Nat.div_le_div_right
  rw [Int.toNat_le]
  rw [gridSum,quadratureFast_eq,iSum_eq,foldGrid_eq,Nat.cast_sum]
  apply sum_le_sum
  intro r hr
  apply panel_upper
  intro k hk
  have h₁ := (within h.pos (mem_range.mp hr)).mp hk
  let t := i+r+P.stride*k
  have hv : t ∈ Ico i j := by rw [mem_Ico]; unfold t; omega
  have hn := (show (0:ℤ) ≤ R t*(d:ℤ) by positivity).trans (ht t hv)
  dsimp only
  rw [he,Nat.cast_mul]
  congr 1
  change A+B*(t:ℤ) = ((A.toNat+B.toNat*t-(-A).toNat:ℕ):ℤ)
  have hh : (↑(B.toNat*t):ℤ) = B*t := by rw [Nat.cast_mul,Int.toNat_of_nonneg hb]
  omega

def quickSplit (P : RowPlan) (F : ℕ → ℕ) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.cheapLeaf F i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.cheapLeaf F i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.quickSplit F j A B d k ks).map (P.cheapLeaf F i k A B d + ·) else none
    else P.quickSplit F j A B d i ks

theorem quickSplit_sound (h : P.Sound g) (hf : ∀ t, P.eval t = (F t:ℤ)) (hd : 0<d) (hb₀ : 0≤B) (hh : P.quickSplit F j A B d i ks=some c)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [quickSplit] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact cheapLeaf_sound h hf ‹_› hd hb₀ ht
    contradiction
  | cons k ks ih =>
    rw [quickSplit] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact cheapLeaf_sound h hf ‹_› hd hb₀ ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (cheapLeaf_sound h hf hk hd hb₀ ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

def quickConst (P : RowPlan) (F : ℕ → ℕ) (s t x : ℕ) := P.quickSplit F t x 0 1 s P.breaks

theorem quickConst_sound (h : P.Sound g) (hf : ∀ t, P.eval t = (F t:ℤ)) (hh : P.quickConst F s t x=some c) :
    (∑ k ∈ Ico s t,g k*x) ≤ c := by
  refine quickSplit_sound h hf (by decide : 0<1) (by decide : (0:ℤ) ≤ 0) hh (R:=fun _ => x) ?_
  intro k hk
  simp

def quickRamp (P : RowPlan) (F : ℕ → ℕ) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.quickConst F s a x) (P.quickSplit F t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)

theorem quickRamp_sound (h : P.Sound g) (hf : ∀ t, P.eval t = (F t:ℤ)) (hs : s≤t) (hi : i<j) (hq : 0<q) (hd : 0<d)
    (hh : P.quickRamp F s t q d i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s ((i*d+q-1)/q))
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (quickSplit_sound h hf (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) (by positivity) hn ?_)
  · refine le_trans (le_of_eq ?_) (quickConst_sound h hf hm)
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

def quickList (P : RowPlan) (F : ℕ → ℕ) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.quickConst F s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.quickRamp F s r q (6*radius u) i x j y) (P.quickList F w u q r j y xs) else none

theorem quickList_sound (h : P.Sound g) (hf : ∀ t, P.eval t = (F t:ℤ)) (hs : s≤w+1) (hq : 0<q)
    (hh : P.quickList F w u q s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*bdr u q i x xs k) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [bdr,march]
    exact quickConst_sound h hf hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [quickList] at hh
    split at hh
    · rename_i hi
      let r := max s (stop w u q j)
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      have hd : 0<6*radius u := by unfold radius;split <;> decide
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (quickRamp_sound h hf ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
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

def quickCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem quickBound (ha : w ≤ a) (ht : w-u ≤ a-b) (hb : b ≤ a) (hu : u ≤ w)
    (hq : 0<q) (hq' : q ≤ u) (he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b)
    (hok : quickCheck a w b u q i x c xs=true) :
    rowSeries (count a w b u q) w u q 0 i x xs ≤ c := by
  unfold quickCheck at hok
  split at hok
  · contradiction
  rename_i z hz
  rw [decide_eq_true_eq] at hok
  rw [rowSeries_eq _ hq (Nat.zero_le _)]
  have hs := RowPlan.quickList_sound (ordinaryPlan_sound ha ht hb hu hq' he) (paidRows_clear ha ht hb hu hq' he) (Nat.zero_le _) hq hz
  simp_rw [count_eq ha ht] at hs
  exact hs.trans hok

theorem quickCard (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → quickCheck a w b u q i x c xs=true) :
    Card b u a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine card hp ?_
  intro q hq hk
  refine quickBound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end Aster71.Swell
end
