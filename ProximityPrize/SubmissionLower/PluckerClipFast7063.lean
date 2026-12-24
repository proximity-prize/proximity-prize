import ProximityPrize.SubmissionLower.PluckerClip7063
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns.Tight.Clip
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Band Fast
variable {F U V R : ℕ → ℤ} {D w g A s l cap q k n : ℕ}

def shelfPrefix (F U : ℕ → ℤ) (n w : ℕ) :=
  let u := w/2+1
  let a := min n u
  let b := min n (w+1)
  sheet F U once once 0 w a +
  sheet (pull F a) (pull U a) (fun _ => (u:ℤ)) (fun i => (w:ℤ)+1-loc a i) a w (b-a) +
  sheet (pull F b) (pull U b) (fun _ => (u:ℤ)) (fun _ => 0) b w (n-b)

lemma shelfPrefix_eq (hf : Deg F 1) (hx : Deg U 1) (n w : ℕ) :
    (∑ i ∈ range n, Band.shelf (F i) (U i) i w) = shelfPrefix F U n w := by
  let u := w/2+1
  let a := min n u
  let b := min n (w+1)
  have hu : u ≤ w+1 := by unfold u;omega
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  have hab : a ≤ b := by dsimp [a,b];omega
  rw [split_at _ hab (min_le_left _ _)]
  unfold shelfPrefix
  dsimp only
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · have h₀ (i) (hi : i < a) : (shelfN (0+i) w:ℤ) = once i := by
      simp only [shelfN,once,a,u] at *;omega
    have h₁ (i) (hi : i < a) : (shelfJ (0+i) w:ℤ) = once i := by
      simp only [shelfJ,shelfN,once,a,u] at *;omega
    simpa only [zero_add] using sheet_eval hf hx he he h₀ h₁
  · refine sheet_eval (l:=a) (w:=w) (n:=b-a) (hf.move a) (hx.move a) (Deg.of_const (↑u) 1)
      ((Deg.of_const ((w:ℤ)+1) 1).sub (loc_deg a)) ?_ ?_
    · intro i hi;simp only [shelfN,u,a,b] at *;omega
    intro i hi;simp only [shelfJ,shelfN,loc,u,a,b] at *;omega
  · refine sheet_eval (l:=b) (w:=w) (n:=n-b) (hf.move b) (hx.move b) (Deg.of_const (↑u) 1) (Deg.of_const 0 1) ?_ ?_
    · intro i hi;simp only [shelfN,u,b] at *;omega
    intro i hi; unfold shelfJ shelfN; dsimp [b] at hi ⊢;omega

def holdInt (F U V R : ℕ → ℤ) (l g n : ℕ) :=
  lift F U V 1 n -
  lift F (fun i => U i-loc l i-1) V 2 n +
  (rise F (fun i => U i-2*V i+3*g) R 2 n -
    rise F (fun i => U i-loc l i-1-V i+3*g) R 1 n)
lemma holdInt_eval (hf : Deg F 1) (hx : Deg U 1) (hv : Deg V 1) (hr : Deg R 1)
    {l g : ℕ}
    (hj : ∀ i < n, (vaultJ (l+i) g:ℤ) = V i)
    (hk : ∀ i < n, (vaultK (l+i) g:ℤ) = R i) :
    (∑ i ∈ range n, vaultInt (F i) (U i) (l+i) g) = holdInt F U V R l g n := by
  have hh := (hx.sub (loc_deg l)).sub (Deg.of_const 1 1)
  rw [holdInt,←lift_eq hf hx hv hj (Or.inl rfl),←lift_eq hf hh hv hj (Or.inr rfl),
    ←rise_eq hf ((hx.sub (hv.scalar 2)).add (Deg.of_const (3*g:ℤ) 1)) hr hk
      (Or.inr rfl),←rise_eq hf ((hh.sub hv).add (Deg.of_const (3*g:ℤ) 1)) hr hk (Or.inl rfl),
    ←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←hj i (mem_range.mp hi)]
  rfl

def vaultPrefix (F U : ℕ → ℤ) (n g : ℕ) :=
  let j := min n (g+1)
  holdInt F U once (fun _ => 0) 0 g j +
    holdInt (pull F j) (pull U j) (fun _ => (g+1:ℕ)) once j g (n-j)
lemma vaultPrefix_eq (hf : Deg F 1) (hx : Deg U 1) (n g : ℕ) :
    (∑ i ∈ range n, vaultInt (F i) (U i) i g) = vaultPrefix F U n g := by
  let j := min n (g+1)
  have he : Deg once 1 := Deg.id.add (Deg.of_const 1 1)
  rw [Band.portions (G:=fun i => vaultInt (F i) (U i) i g)
    (H:=fun i => vaultInt (F (j+i)) (U (j+i)) (j+i) g) (min_le_left _ _)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  unfold vaultPrefix
  dsimp only
  refine congrArg₂ (·+·) ?_ ?_
  · have h₁ (i) (hi : i < j) : (vaultJ (0+i) g:ℤ) = once i := by
      unfold vaultJ once j at *;omega
    have h₂ (i) (hi : i < j) : (vaultK (0+i) g:ℤ) = 0 := by
      unfold vaultK vaultJ j at *;omega
    simpa only [zero_add] using holdInt_eval hf hx he (Deg.of_const 0 1) h₁ h₂
  refine holdInt_eval (l:=j) (n:=n-j) (g:=g) (hf.move j) (hx.move j)
    (Deg.of_const _ 1) he ?_ ?_
  · intro i hi;unfold vaultJ j at *;omega
  · intro i hi;unfold vaultK vaultJ once j at *;omega

lemma piece_sum (f G H : ℕ → ℤ) {b n : ℕ} (h : b ≤ n)
    (h1 : ∀ i < b, f i = G i) (h2 : ∀ i < n-b, f (b+i) = H (b+i)) :
    (∑ i ∈ range n, f i) =
      (∑ i ∈ range b, G i) + (∑ i ∈ range n, H i) - ∑ i ∈ range b, H i := by
  rw [Band.portions h h1 h2]
  have h3 := Band.portions (F:=H) (G:=H) (H:=fun i => H (b+i)) h
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h3]
  ring

def mark (D w s l cap : ℕ) : ℕ :=
  let K := w+(D+w)
  let T := w+l+cap
  if T ≤ K-s then min (D+1) (K-s-T+1) else 0

lemma cut_low {i : ℕ} (hi : i < mark D w s l cap) :
    cut D w s l cap i = w+(D+w)-i-s := by
  unfold mark at hi
  dsimp only at hi
  split_ifs at hi <;> unfold cut cutoff <;> omega
lemma cut_high {i : ℕ} (hi : mark D w s l cap ≤ i) (hD : i ≤ D) :
    cut D w s l cap i = w+l+cap := by
  unfold mark at hi
  dsimp only at hi
  split_ifs at hi <;> unfold cut cutoff <;> omega
lemma mark_le (D w s l cap : ℕ) : mark D w s l cap ≤ D+1 := by
  unfold mark;dsimp only;split_ifs <;> omega

def clipSumFast (D w g s l cap : ℕ) : ℤ :=
  let K : ℤ := w+(D+w:ℕ)
  let T : ℤ := w+l+cap
  let a := mark D w s l cap
  let b := min (D+1) (cap+1)
  let F := fun i : ℕ => K-i-s-T
  let zero := fun _ : ℕ => (0:ℤ)
  let up := fun i : ℕ => (i:ℤ)+s
  let flat := fun _ : ℕ => K-T
  let seed := fun _ : ℕ => (s:ℤ)
  let tail := fun i : ℕ => K-T-i
  let fee := fun i : ℕ => K-w-l-i
  (-(shelfPrefix F up a w + shelfPrefix zero flat (D+1) w - shelfPrefix zero flat a w) +
    (vaultPrefix F seed a g + vaultPrefix zero tail (D+1) g - vaultPrefix zero tail a g) +
    (shelfPrefix zero flat b w + shelfPrefix zero fee (D+1) w - shelfPrefix zero fee b w))

lemma clipSumFast_eq (hs : s ≤ w) :
    tally (clipFee D w g s l cap) (D+1) = clipSumFast D w g s l cap := by
  let K : ℤ := w+(D+w:ℕ)
  let T : ℤ := w+l+cap
  let a := mark D w s l cap
  let b := min (D+1) (cap+1)
  let F := fun i : ℕ => K-i-s-T
  let zero := fun _ : ℕ => (0:ℤ)
  let up := fun i : ℕ => (i:ℤ)+s
  let flat := fun _ : ℕ => K-T
  let seed := fun _ : ℕ => (s:ℤ)
  let tail := fun i : ℕ => K-T-i
  let fee := fun i : ℕ => K-w-l-i
  have Fa : Deg F 1 := ((Deg.of_const K 1).sub Deg.id).sub (Deg.of_const _ 1) |>.sub (Deg.of_const _ 1)
  have za : Deg zero 1 := Deg.of_const 0 1
  have ua : Deg up 1 := Deg.id.add (Deg.of_const _ 1)
  have xa : Deg flat 1 := Deg.of_const _ 1
  have sa : Deg seed 1 := Deg.of_const _ 1
  have ta : Deg tail 1 := (Deg.of_const _ 1).sub Deg.id
  have pa : Deg fee 1 := (Deg.of_const _ 1).sub Deg.id
  have ha : a ≤ D+1 := mark_le _ _ _ _ _
  have hb : b ≤ D+1 := min_le_left _ _
  have e1 := piece_sum
    (fun i => shelf ((cut D w s l cap i:ℤ)-T) (K-cut D w s l cap i) i w)
    (fun i => shelf (F i) (up i) i w) (fun i => shelf (zero i) (flat i) i w) ha
    (fun i hi => by rw [cut_low hi]; congr 1 <;> dsimp [K,T,F,up] <;> omega)
    (fun i hi => by rw [cut_high (by dsimp [a];omega) (by omega)]; congr 1 <;> dsimp [K,T,zero,flat] <;> omega)
  have e2 := piece_sum
    (fun i => vaultInt ((cut D w s l cap i:ℤ)-T) (K-i-cut D w s l cap i) i g)
    (fun i => vaultInt (F i) (seed i) i g) (fun i => vaultInt (zero i) (tail i) i g) ha
    (fun i hi => by rw [cut_low hi]; congr 1 <;> dsimp [K,T,F,seed] <;> omega)
    (fun i hi => by rw [cut_high (by dsimp [a];omega) (by omega)]; congr 1 <;> dsimp [K,T,zero,tail] <;> omega)
  have e3 := piece_sum
    (fun i => shelf 0 (K-stop w l cap i) i w)
    (fun i => shelf (zero i) (flat i) i w) (fun i => shelf (zero i) (fee i) i w) hb
    (fun i hi => by unfold stop; rw [max_eq_left (by dsimp [b] at hi;omega)]; congr 1 <;> dsimp [K,T,zero,flat] <;> omega)
    (fun i hi => by unfold stop; rw [max_eq_right (by dsimp [b] at hi;omega)]; congr 1 <;> dsimp [K,T,zero,fee] <;> omega)
  rw [shelfPrefix_eq Fa ua,shelfPrefix_eq za xa,shelfPrefix_eq za xa] at e1
  rw [vaultPrefix_eq Fa sa,vaultPrefix_eq za ta,vaultPrefix_eq za ta] at e2
  rw [shelfPrefix_eq za xa,shelfPrefix_eq za pa,shelfPrefix_eq za pa] at e3
  rw [tally_eq]
  unfold clipFee
  change (∑ i ∈ range (D+1),
    (-shelf ((cut D w s l cap i:ℤ)-T) (K-cut D w s l cap i) i w +
    vaultInt ((cut D w s l cap i:ℤ)-T) (K-i-cut D w s l cap i) i g +
    shelf 0 (K-stop w l cap i) i w)) = _
  rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,e1,e2,e3]
  rfl

def clipFast (D w g A s l cap : ℕ) :=
  Fast.bonus D w g A s l + clipSumFast D w g s l cap
def checkClipFast (D w g A s l cap : ℕ) (ρ : ℤ) :=
  decide (w≤D) && decide (g≤D) && decide (s≤w) && decide (D+s+l≤A+1+w) &&
    decide (D≤A+1) && decide (ρ≤clipFast D w g A s l cap)
lemma approveClipFast (D w g A s l cap : ℕ) (ρ : ℤ) (h : checkClipFast D w g A s l cap ρ = true) :
    Earn D w g A ρ := by
  simp only [checkClipFast,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hg⟩,hs⟩,hh⟩,ha⟩,hr⟩ := h
  unfold clipFast at hr
  rw [←clipSumFast_eq hs] at hr
  exact le_trans hr (clipEarn hw hg hs hh ha)
#print axioms approveClipFast
end
end Koala7054.Columns.Tight.Clip
