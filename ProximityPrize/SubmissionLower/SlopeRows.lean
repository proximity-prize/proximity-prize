-- Optimized pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem OnLine.volume_hi (h : OnLine p q i j l) (a w r d : ℕ) :
    BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.volume_eq (h : OnLine p q i j l) (r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

def entryFee (d L b u a w y r m e δ : ℕ) :=
  volumeTestFast b u a w y r d (Contact.limitAt d L m e) L δ

def interval (b u d r n i l a w y m e δ : ℕ) :=
  Nat.ble d 178353 && Nat.ble (e * (l + 178353 - d) + l) (m * 178353) &&
  Nat.ble (d * a) (Contact.limitAt d l m e) && Tests.belowFast b u (a + b) (w + u) n &&
  meterFast b u a w y r m e δ &&
  entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ

theorem interval_sound (h : interval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.SlopeSupply d b u n r j := by
  simp only [interval,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h3a,h3b⟩,hd⟩,hb0⟩,hm⟩,h₁⟩,h₂⟩ := h
  have h₃ : allowed d l m e := ⟨h3a, h3b⟩
  have hb := Tests.belowFast_sound hb0
  rw [meterFast_eq] at hm
  refine ⟨_,_,_,_,_,_,hm,?_,hb⟩
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (volumeTestFast_sound h₁) (volumeTestFast_sound h₂)


structure SlopeStep where
  a : ℕ
  w : ℕ
  m : ℕ
  e : ℕ
  y : ℕ
  edge : ℕ
  fee : ℕ

def slopeList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => Nat.blt hi i
  | i,hi,t::ts => interval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      slopeList d b u n r (t.edge+1) hi ts

theorem slopeList_sound {ts : List SlopeStep} (h : slopeList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.SlopeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [slopeList,Nat.blt_eq] at h
    omega
  | cons t ts ih =>
    rw [slopeList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact interval_sound h.1 hi hj
    exact ih h.2 (by omega)

theorem split_grid {ts : List Step} (tall : Tests.Below b u (229+b) (98+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l → Contact.SlopeSupply d b u n r j)
    (hi : schedule d b u n (l+1) ts = true) : Contact.GridCertificate d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inr (Or.inl (low r j hr hr' hj h))
  exact Or.inl (schedule_sound hi (by omega) hj')

end Aster71.Biv
end
end
