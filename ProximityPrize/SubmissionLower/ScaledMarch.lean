-- RidgeFrequency
import ProximityPrize.SubmissionLower.JointRows
set_option linter.all false

set_option autoImplicit false

section RidgeFrequency
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Aster71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ} {m : ℕ}

def repeatFlag (e : ℕ) : ℚ := if e = 1 then 0 else 1
def repeatRate (S : Finset J) (w : J → ℕ) :=
  (∑ x ∈ S,repeatFlag (w x))/(S.card:ℚ)

theorem repeat_line (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (i j : ℕ) :
    (1-repeatRate S w)*j ≤ meanDebt S w i (i+j) ∧
    (1+repeatRate S w)*j-2*i*meanExtra S w ≤ meanDebt S w i (i+j) := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h (x : J) (hx : x ∈ S) :
      (j:ℚ)-j*repeatFlag (w x) ≤ debt (i+j) i (w x) ∧
      (j:ℚ)+j*repeatFlag (w x)-2*i*((w x:ℚ)-1) ≤ debt (i+j) i (w x) := by
    by_cases he : w x = 1
    · simp [he,repeatFlag,debt]
    have ht : 2 ≤ w x := by have := (hw x hx).1;omega
    have hz := Nat.mul_le_mul_left (i+j-i*w x) ht
    have hz' : 2*(i+j) ≤ (i+j-i*w x)*w x+2*(i*w x) := by omega
    have h₀ : 2*((i:ℚ)+j) ≤ debt (i+j) i (w x)+2*(i*w x) := by
      unfold debt
      exact_mod_cast hz'
    rw [repeatFlag,ite_eq_right he]
    constructor
    · rw [mul_one,sub_self]; unfold debt; positivity
    linarith only [h₀]
  have h₁ := sum_le_sum (s:=S) fun x hx => (h x hx).1
  have h₂ := sum_le_sum (s:=S) fun x hx => (h x hx).2
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h₁
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at h₂
  unfold repeatRate meanDebt meanExtra
  constructor
  · field_simp; linarith only [h₁]
  field_simp; linarith only [h₂]

end Aster71.Layers
end
end RidgeFrequency

section RidgeLimit
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {h k c z d U V W x₀ y₀ : ℚ} {N M : ℕ}

theorem large_triangle_trim (F : ℕ → ℕ → ℚ) (hF : ∀ i j,0 ≤ F i j)
    (N R : ℕ) (hn : N ≤ 1440000) :
    (∑ j ∈ range N, ∑ i ∈ range (min (j+1) R), F i (j+1)) ≤
      ∑ i ∈ range R, ∑ x ∈ range 1440000, F i (i+x+1) := by
  have hh (j) (_ : j ∈ range N) :
      (∑ i ∈ range (min (j+1) R),F i (j+1)) =
      ∑ i ∈ range R, if i < j+1 then F i (j+1) else 0 := by
    rw [←sum_filter]
    have he : (range R).filter (fun i => i < j+1) = range (min (j+1) R) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ N
  · rw [reindex_row _ hi]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun x _ _ => hF _ _)
  rw [sum_eq_zero]
  · exact sum_nonneg fun _ _ => hF _ _
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)

def largeBill {J : Type} (h k c z d : ℚ) (N : ℕ) (S : Finset J) (w : J → ℕ) :=
  ∑ i ∈ range N,∑ j ∈ range 1440000,meanCell h k c z d S w i (i+j+1)

def DebtLine (S : Finset J) (w : J → ℕ) (d k U x₀ : ℚ) :=
  ∀ i j : ℕ, i*U+j*x₀ ≤ i*k+d*meanDebt S w i (i+j)

theorem ridge_limit (hu : DebtLine S w d k U x₀) (hv : DebtLine S w d k V y₀)
    (hx : 0 < x₀) (hy : x₀ ≤ y₀) (hc : 0 ≤ c)
    (ht : U+M*x₀ ≤ V+M*y₀) (hw : U+M*x₀ ≤ W) (z : ℚ) (i R : ℕ) :
    ∑ j ∈ range R, cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
      tail (z-i*U) x₀ - (y₀/x₀-1)/(1+(y₀/x₀-1))*tail (z-i*W) x₀ := by
  have ha : 0 ≤ y₀/x₀-1 := sub_nonneg.mpr ((one_le_div hx).mpr hy)
  have h₀ (j : ℕ) :
      cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
        cube (z-i*U-(j+1:ℕ)*x₀) := by
    apply cube_mono
    rw [Nat.add_assoc]
    linarith only [hu i (j+1),show (0:ℚ) ≤ (i+(j+1):ℕ)*c by positivity]
  have h₁ (j : ℕ) :
      cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
        cube (z-i*U-(M*i:ℕ)*x₀-(j+1:ℕ)*((1+(y₀/x₀-1))*x₀)) := by
    apply cube_mono
    have he := hv i (M*i+j+1)
    have hi := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i : (0:ℚ) ≤ i)
    have hq : (0:ℚ) ≤ (i+(M*i+j+1):ℕ)*c := by positivity
    rw [Nat.add_assoc i,show (1+(y₀/x₀-1))*x₀ = y₀ by field_simp;ring]
    push_cast at he hi hq ⊢
    linarith only [he,hi,hq]
  refine (kink_sum _ (fun _ => cube_pos _) (z-i*U) hx ha (M*i) R h₀ h₁).trans ?_
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hx) (by positivity)) _
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg i : (0:ℚ) ≤ i)]

theorem ridge_cost (hu : DebtLine S w d k U x₀) (hv : DebtLine S w d k V y₀)
    (hx : 0 < x₀) (hy : x₀ ≤ y₀) (hc : 0 ≤ c)
    (ht : U+M*x₀ ≤ V+M*y₀) (hw : U+M*x₀ ≤ W) (z : ℚ) (N : ℕ) (h : ℚ) :
    largeBill h k c z d N S w ≤
      (gross h z U N - ((y₀-x₀)/y₀)*gross h z W N)/x₀ := by
  have hh := sum_le_sum (s:=range N)
    (fun i _ => ridge_limit hu hv hx hy hc ht hw z i 1440000)
  have h₀ := hx.trans_le hy
  have he : (y₀/x₀-1)/(1+(y₀/x₀-1))=(y₀-x₀)/y₀ := by
    rw [show 1+(y₀/x₀-1)=y₀/x₀ by ring]
    field_simp
  simp only [he] at hh
  unfold largeBill meanCell scaled
  simp only [←sum_div]
  refine (div_le_div_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 6*720*h^2)).trans_eq ?_
  unfold tail fourth
  rw [sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
  ring
end Aster71.Layers
end
end RidgeLimit

section RidgeLines
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Layers
open Finset
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {d k κ U V x₀ y₀ : ℚ} {m : ℕ}

theorem repeat_bounds (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m) :
    0 ≤ repeatRate S w ∧ repeatRate S w ≤ meanExtra S w := by
  have hn : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  unfold repeatRate meanExtra
  constructor
  · refine div_nonneg (sum_nonneg fun x hx => ?_) hn.le
    unfold repeatFlag
    split <;> norm_num
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx => ?_) hn.le
  have h := (hw x hx).1
  by_cases he : w x = 1
  · simp [repeatFlag,he]
  have h₂ : (2:ℚ) ≤ w x := by exact_mod_cast (show 2 ≤ w x by omega)
  rw [repeatFlag,ite_eq_right he]
  linarith

theorem DebtLine.relax (h : DebtLine S w d k U x₀) (hv : V ≤ U) (hy : y₀ ≤ x₀) :
    DebtLine S w d k V y₀ := fun i j =>
  le_trans (add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i))
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg j))) (h i j)

theorem ridge_lines (hs : S.Nonempty) (hw : ∀ x ∈ S,1 ≤ w x ∧ w x ≤ m)
    (hd : 0 < d) (hb : d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ) (k : ℚ) :
    DebtLine S w d k k ((1-repeatRate S w)*d) ∧
    DebtLine S w d k (k-2*meanExtra S w*d) ((1+repeatRate S w)*d) ∧
    DebtLine S w d k (k-κ) ((1+meanExtra S w)*d) ∧
    DebtLine S w d k (k-meanExtra S w*d) d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    linarith only [mul_le_mul_of_nonneg_left (repeat_line hs hw i j).1 hd.le]
  · intro i j
    linarith only [mul_le_mul_of_nonneg_left (repeat_line hs hw i j).2 hd.le]
  · intro i j
    linarith only [mean_second hs hd hb i j]
  intro i j
  linarith only [mul_le_mul_of_nonneg_left (mean_first hs hw i j) hd.le]

end Aster71.Layers
end
end RidgeLines

section RidgeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers

structure RidgeBand where
  stop : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  cut : ℕ

def ridgeLine (k d f a b l r u x : ℕ) :=
  (u = k ∧ x+r ≤ 10000) ∨
  (u*f*10000 + 2*b*d ≤ k*f*10000 ∧ x ≤ 10000+l) ∨
  (u = 0 ∧ x ≤ 10000+a) ∨
  (u*f*10000 + b*d ≤ k*f*10000 ∧ x ≤ 10000)

instance {k d f a b l r u x : ℕ} : Decidable (ridgeLine k d f a b l r u x) := by
  unfold ridgeLine;infer_instance

def RidgeBand.test (B : RidgeBand) (L A h k z d f n a b l : ℕ) :=
  0 < B.u ∧ 0 < B.w ∧ 0 < B.x ∧ B.x ≤ B.y ∧
  ridgeLine k d f a b l B.stop B.u B.x ∧
  ridgeLine k d f a b l B.stop B.v B.y ∧
  B.u*f*10000 + B.cut*d*B.x ≤ B.v*f*10000 + B.cut*d*B.y ∧
  B.u*f*10000 + B.cut*d*B.x ≤ B.w*f*10000 ∧
  A*normI h*d*B.x*B.y + B.y*powerI z B.u n 4*f*10000 <
    L*normI h*d*B.x*B.y + (B.y-B.x)*powerI z B.w n 4*f*10000

instance {B : RidgeBand} {L A h k z d f n a b l : ℕ} :
    Decidable (B.test L A h k z d f n a b l) := by
  unfold RidgeBand.test;infer_instance

def ridgeRow (L A h k z d f n a b : ℕ) : ℕ → List RidgeBand → Bool
  | l, [] => decide (b ≤ l)
  | l, B::bs => decide (B.test L A h k z d f n a b l) &&
      ridgeRow L A h k z d f n a b B.stop bs

def ridgeCheck (L A h k z d f n : ℕ) : ℕ → List (ℕ × List RidgeBand) → Bool
  | _, [] => true
  | a, (b,bs)::rs => ridgeRow L A h k z d f n a b 0 bs && ridgeCheck L A h k z d f n b rs

def ridgeCover (L A h k z d f n : ℕ) (a b : ℕ) (rows : List (ℕ × List RidgeBand)) :=
  (rows.getLast?.map Prod.fst).getD a = b ∧ ridgeCheck L A h k z d f n a rows = true

instance {L A h k z d f n a b : ℕ} {rs : List (ℕ × List RidgeBand)} :
    Decidable (ridgeCover L A h k z d f n a b rs) := by unfold ridgeCover;infer_instance

end Aster71.Tests
end
end RidgeData

section RidgeProof
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {k d f a b l r u x m : ℕ}
theorem ridgeLine.sound (hg : ridgeLine k d f a b l r u x)
    (hd : 0 < d) (hf : 0 < f)
    (hs : S.Nonempty) (hw : ∀ y ∈ S,1 ≤ w y ∧ w y ≤ m)
    (hb : ((d:ℚ)/f)*(∑ y ∈ S,((w y:ℚ)-1)*w y) ≤ S.card*(k:ℚ))
    (ha : (a:ℚ)/10000 ≤ meanExtra S w) (hz : meanExtra S w ≤ (b:ℚ)/10000)
    (hl : (l:ℚ)/10000 ≤ repeatRate S w) (hr : repeatRate S w ≤ (r:ℚ)/10000) :
    DebtLine S w ((d:ℚ)/f) k u ((x:ℚ)/10000*((d:ℚ)/f)) := by
  have hf' : (0:ℚ) < f := by positivity
  have hd' : 0 < (d:ℚ)/f := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ridge_lines hs hw hd' hb (k:ℚ)
  rcases hg with ⟨hu,hx⟩|⟨hu,hx⟩|⟨hu,hx⟩|⟨hu,hx⟩
  · subst u
    refine h₁.relax le_rfl (mul_le_mul_of_nonneg_right ?_ hd'.le)
    have hx' : (x:ℚ)+r ≤ 10000 := by exact_mod_cast hx
    linarith
  · refine h₂.relax ?_ (mul_le_mul_of_nonneg_right ?_ hd'.le)
    · have hu' : (u:ℚ)*f*10000 + 2*b*d ≤ (k:ℚ)*f*10000 := by exact_mod_cast hu
      have he := mul_le_mul_of_nonneg_right hz hd'.le
      have hh : (u:ℚ)+2*((b:ℚ)/10000)*((d:ℚ)/f) ≤ k := by
        field_simp
        linarith only [hu']
      linarith only [hh,he]
    have hx' : (x:ℚ) ≤ 10000+l := by exact_mod_cast hx
    linarith
  · subst u
    refine h₃.relax (by simp) (mul_le_mul_of_nonneg_right ?_ hd'.le)
    have hx' : (x:ℚ) ≤ 10000+a := by exact_mod_cast hx
    linarith
  refine h₄.relax ?_ ?_
  · have hu' : (u:ℚ)*f*10000 + b*d ≤ (k:ℚ)*f*10000 := by exact_mod_cast hu
    have he := mul_le_mul_of_nonneg_right hz hd'.le
    have hh : (u:ℚ)+((b:ℚ)/10000)*((d:ℚ)/f) ≤ k := by
      field_simp
      linarith only [hu']
    linarith only [hh,he]
  have hx' : (x:ℚ) ≤ 10000 := by exact_mod_cast hx
  exact mul_le_of_le_one_left hd'.le (by linarith)
end Aster71.Tests
end
end RidgeProof

section RidgeSound
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {k d f a b l m L A h z n : ℕ} {B : RidgeBand}
theorem RidgeBand.sound (hg : B.test L A h k z d f n a b l)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    (hs : S.Nonempty) (hw : ∀ y ∈ S,1 ≤ w y ∧ w y ≤ m)
    (hb : ((d:ℚ)/f)*(∑ y ∈ S,((w y:ℚ)-1)*w y) ≤ S.card*(k:ℚ))
    (ha : (a:ℚ)/10000 ≤ meanExtra S w) (hz : meanExtra S w ≤ (b:ℚ)/10000)
    (hl : (l:ℚ)/10000 ≤ repeatRate S w) (hr : repeatRate S w ≤ (B.stop:ℚ)/10000)
    (c : ℕ) : (A:ℚ)+largeBill h k c z ((d:ℚ)/f) n S w < L := by
  obtain ⟨hu,hw',hx,hxy,h₁,h₂,h₃,h₄,h₅⟩ := hg
  have hf' : (0:ℚ) < f := by positivity
  have hd' : (0:ℚ) < d := by positivity
  have hy := hx.trans_le hxy
  have hxy' : (B.x:ℚ) ≤ B.y := by exact_mod_cast hxy
  have l₁ := h₁.sound hd hf hs hw hb ha hz hl hr
  have l₂ := h₂.sound hd hf hs hw hb ha hz hl hr
  have ht : (B.u:ℚ)+B.cut*(((B.x:ℚ)/10000)*((d:ℚ)/f)) ≤ B.v+B.cut*(((B.y:ℚ)/10000)*((d:ℚ)/f)) := by
    have he : (B.u:ℚ)*f*10000 + B.cut*d*B.x ≤ (B.v:ℚ)*f*10000+B.cut*d*B.y := by exact_mod_cast h₃
    field_simp
    linarith only [he]
  have hv : (B.u:ℚ)+B.cut*(((B.x:ℚ)/10000)*((d:ℚ)/f)) ≤ B.w := by
    have he : (B.u:ℚ)*f*10000 + B.cut*d*B.x ≤ (B.w:ℚ)*f*10000 := by exact_mod_cast h₄
    field_simp
    linarith only [he]
  have he := ridge_cost l₁ l₂ (by positivity)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxy' (by norm_num)) (by positivity))
    (Nat.cast_nonneg c) ht hv z n h
  refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
  rw [gross_score hu,gross_score hw']
  have hi : (A:ℚ)*normI h*d*B.x*B.y + (B.y:ℚ)*powerI z B.u n 4*f*10000 <
      (L:ℚ)*normI h*d*B.x*B.y + ((B.y:ℚ)-B.x)*powerI z B.w n 4*f*10000 := by
    have hi' := Nat.cast_lt (α:=ℚ) |>.mpr h₅
    push_cast [Nat.cast_sub hxy] at hi'
    exact hi'
  have hn : (0:ℚ) < normI h := by unfold normI; positivity
  field_simp
  linarith only [hi]
end Aster71.Tests
end
end RidgeSound

section RidgeScan
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Tests
open Aster71.Layers
variable {J : Type} {S : Finset J} {w : J → ℕ}
variable {k d f a b l m L A h z n : ℕ}

theorem ridgeRow.sound {bs : List RidgeBand} (ht : ridgeRow L A h k z d f n a b l bs)
    (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    (hs : S.Nonempty) (hw : ∀ y ∈ S,1 ≤ w y ∧ w y ≤ m)
    (hb : ((d:ℚ)/f)*(∑ y ∈ S,((w y:ℚ)-1)*w y) ≤ S.card*(k:ℚ))
    (ha : (a:ℚ)/10000 ≤ meanExtra S w) (hz : meanExtra S w ≤ (b:ℚ)/10000)
    (hl : (l:ℚ)/10000 ≤ repeatRate S w) (h₀ : bs ≠ [] ∨ (l:ℚ)/10000 < repeatRate S w)
    (c : ℕ) : (A:ℚ)+largeBill h k c z ((d:ℚ)/f) n S w < L := by
  induction bs generalizing l with
  | nil =>
    simp only [ridgeRow,decide_eq_true_eq] at ht
    have h₁ : (b:ℚ) ≤ l := by exact_mod_cast ht
    exact False.elim (by linarith only [h₁,(repeat_bounds hs hw).2,hz,h₀.resolve_left (by simp)])
  | cons B bs ih =>
    simp only [ridgeRow,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_or_gt (repeatRate S w) ((B.stop:ℚ)/10000) with he|he
    · exact RidgeBand.sound ht.1 hh hd hf hs hw hb ha hz hl he c
    exact ih ht.2 he.le (Or.inr he)

theorem ridgeCover.sound {rs : List (ℕ × List RidgeBand)} (ht : ridgeCover L A h k z d f n a b rs)
    (hrows : ∀ t ∈ rs, t.2 ≠ []) (hh : 0 < h) (hd : 0 < d) (hf : 0 < f)
    (hs : S.Nonempty) (hw : ∀ y ∈ S,1 ≤ w y ∧ w y ≤ m)
    (hb : ((d:ℚ)/f)*(∑ y ∈ S,((w y:ℚ)-1)*w y) ≤ S.card*(k:ℚ))
    (ha : (a:ℚ)/10000 ≤ meanExtra S w) (hz : meanExtra S w ≤ (b:ℚ)/10000)
    (hc : rs ≠ [] ∨ (a:ℚ)/10000 < meanExtra S w)
    (c : ℕ) : (A:ℚ)+largeBill h k c z ((d:ℚ)/f) n S w < L := by
  induction rs generalizing a with
  | nil =>
    have he : a = b := by simpa using ht.1
    subst a
    exact False.elim ((not_lt.mpr hz) (hc.resolve_left (by simp)))
  | cons t rs ih =>
    obtain ⟨u,bs⟩ := t
    obtain ⟨he,ht⟩ := ht
    simp only [ridgeCheck,Bool.and_eq_true] at ht
    rcases le_or_gt (meanExtra S w) ((u:ℚ)/10000) with hu|hu
    · exact ridgeRow.sound ht.1 hh hd hf hs hw hb ha hu
        (by simpa using (repeat_bounds hs hw).1) (Or.inl (hrows (u,bs) (by simp))) c
    have he' : (rs.getLast?.map Prod.fst).getD u = b := by
      cases rs with
      | nil => simpa using he
      | cons q qs =>
        simp only [List.getLast?_cons_cons] at he
        cases ht : (q :: qs).getLast? with
        | none => simp at ht
        | some v => rw [ht] at he; exact he
    exact ih ⟨he',ht.2⟩ (fun t h => hrows t (List.mem_cons_of_mem _ h)) hu.le (Or.inr hu)

end Aster71.Tests
end
end RidgeScan

section RidgeMargin
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}
variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}
structure ExactMargin (B : Box Coord) (b u l a w : ℕ) (T : Finset J) (e : J → ℕ) (f ε : ℚ) : Prop where
  pos : 0 < ε
  window : ∃ τ : ℚ,0 ≤ τ ∧ ((a+3:ℕ):ℚ) ≤ (τ/l)*B.a ∧ ((w+3:ℕ):ℚ) ≤ (τ/l)*B.b ∧
    117200*charge B l b u (a+3) (w+3)*τ*((720/f)*((∑ x ∈ T,e x:ℕ):ℚ)) ≤ ε^2*f

namespace Tested
variable (h : Tested B H b u l T y e f κ)
include h

theorem exact_error (hm : ExactMargin B b u l a w T e f ε) :
    ∃ L : ℚ, 0 ≤ L ∧ ((a+3:ℕ):ℚ) ≤ L*B.a ∧ ((w+3:ℕ):ℚ) ≤ L*B.b ∧
      2*(117200/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((f/720)*ε)^2 := by
  obtain ⟨τ,hτ,h₁,h₂,hε⟩ := hm.window
  exact ⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
    cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
      (charge_nonneg h.model.room _ _ _ _ _) (by have hf := h.price; apply le_of_eq; field_simp) hε⟩

end Tested

namespace Tested
variable (h : Tested B H b u l S y e f κ)
include h
theorem exact_bound [Infinite E] (hm : ExactMargin B b u l a w S e f ε)
    (ha : a₀ ≤ a) (hw : w₀ ≤ w) (hV : V ≤ flat.frame E a₀ w₀)
    (hv : ∀ F ∈ V,∀ x ∈ S,F ∈ thick (y x) (v x)) :
    6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
      cube (charge B l b u (a₀+3) (w₀+3)+ε -
        (720/f)*((∑ x ∈ S,v x*e x:ℕ):ℚ)) := by
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := h.exact_error hm
  have ha' := Nat.add_le_add_right ha 3
  have hw' := Nat.add_le_add_right hw 3
  rw [←cap_eq h.model.room.toStandard] at hV
  have he := h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
    (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
    hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
    (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
    (v:=v) (fun F hF x hx => Ideal.mem_sup_right (hv F hF x hx))
  rw [h.model.leading,renormalize h.scale] at he
  exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem exact_residual_bound [Infinite E] (hm : ExactMargin B b u l a w S e f ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0) (i : ℕ) :
    6*720*(strength B l b u)^2*partAt H D V j z i ≤
      cube (charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t -
        i*charge B l b u b u - j*charge B l b u r t -
        (720/f)*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
  have hH : TypeCap H b u := by
    have h₁ := h.model.degree
    have h₂ := h.model.index
    rw [h.model.room.first,one_weight] at h₁
    rw [h.model.room.second] at h₂
    exact ⟨h.model.prime,h₁,h₂⟩
  have hh := envelope hV.cap hp hH j i
  by_cases h₀ : residual D H V j z i = ⊥
  · rw [partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
    exact cube_pos _
  have h₁ := h.exact_bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
    (v:=fun x => j-i*e x) (fun F hF x hx => hV.residual_contact hS hd h.orders hF _ hx)
  refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
  obtain ⟨ha,hw⟩ := hh.fit h₀
  linarith only [charge_balance h.model.room l ha hw]

end Tested

variable {P : ℕ → MvPolynomial Coord E → Prop} {N : ℕ} {σ : ℚ}
namespace Supply
variable (h : Supply T y a w N P σ)
include h
theorem exact_layer [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : ExactMargin B b u l a w S e f ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) (hj : j < N) :
    finrank E (h.spaces j) ≤
      roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (min (j+1) (depthBound a r z L)),
        meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) S e i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS₀)
  have hdens : density f S.card * meanDebt S e i (j+1) =
      (720/f)*((∑ x ∈ S,((j+1)-i*e x)*e x:ℕ):ℚ) := by
    unfold density meanDebt debt
    rw [←Nat.cast_sum]
    field_simp
  unfold meanCell scaled center
  rw [hdens,le_div_iff₀ (by positivity),mul_comm]
  exact hd.exact_residual_bound hm hp (h.proper j hj) hS hD i

theorem exact_account [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b) (hn : N ≤ 1440000)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : ExactMargin B b u l a w S e f ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) :
    σ ≤ occupancy a w b u r t z N +
      largeBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.exact_layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
  rw [sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
  have h₁ := large_triangle_trim
    (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
      (center B l b u a w r t z ε) (density f S.card) S e)
    (fun i j => scaled_pos ..) N (depthBound a r z L) hn
  unfold largeBill occupancy
  exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply

end Aster71.Layers
end
end RidgeMargin
