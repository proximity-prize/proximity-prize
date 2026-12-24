import ProximityPrize.SubmissionLower.RankTrade7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section

open Finset Module
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7014.Bezout4Cap
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Absolute

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B ss tt T i k n d j a b : ℕ} {W : Ideal Poly5} {x y : Jets5} {f : Poly5}

lemma boxed (h : fits D w A B (pack BaseField f)) : f ∈ box D w A B := by
  simpa only [AlgEquiv.symm_apply_apply] using h.member

abbrev units (A B : ℕ) := (A+1)*(B+1)
abbrev used (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A B ss tt n : ℕ) := 2*finrank BaseField (denseRows M F D w A B ss tt n)

def off (D w i δ : ℕ) := min (D-w) (i*(δ-1))
def remain (D w t ξ : ℕ) := D+1-w+t-t*(ξ-1)
def small (D w A B t : ℕ) (x : Jets5) :=
  if t*peak5 geo x + (w-2*t) ≤ D ∧ t*peak5 tagZ x ≤ A ∧ t*peak5 tagV x ≤ B then
    units (A-t*peak5 tagZ x) (B-t*peak5 tagV x)*points (D-t*peak5 geo x) (w-2*t)
  else 0

def large (D w A B i : ℕ) (x : Jets5) :=
  (A+1-i*peak5 tagZ x)*(B+1-i*peak5 tagV x)*points (D-i-off D w i (peak5 geo x)) (w-i)

namespace Side
variable (h : Side M F D w A B ss tt T W x)
include h

lemma upper {inner : System} [Module.Finite BaseField inner] (hi : i ≤ p7000) (hn : T+i ≤ n+1)
    (hz : inner ≤ box d j a b) (hj : j ≤ d)
    (hd : D ≤ d+i*peak5 geo x) (hw : w ≤ j+i*peak5 wt x)
    (ha : A ≤ a+i*peak5 tagZ x) (hb : B ≤ b+i*peak5 tagV x)
    (hh : ∀ f ∈ denseRows M F D w A B ss tt n, ∀ g ∈ inner,
      pack BaseField f = x^i*pack BaseField g → f = 0) :
    used M F D w A B ss tt n + 2*finrank BaseField inner ≤ units a b*points d j := by
  haveI : Module.Finite BaseField (denseRows M F D w A B ss tt n) := finite_dense
  haveI : Module.Finite BaseField (box d j a b) := finite_box
  unfold used units
  rw [←box_rank hj,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  refine mul_bound (i:=i) h.nonzero hz ?_ hh
  intro f hf
  obtain ⟨y,hy⟩ := h.divides hf hi hn
  refine ⟨(pack BaseField).symm y,?_,by rwa [AlgEquiv.apply_symm_apply]⟩
  by_cases hy0 : y = 0
  · rw [hy0,map_zero]
    exact Submodule.zero_mem _
  have hfit := fits_of (dense_sub hf)
  rw [hy] at hfit
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits.pow_mul h.nonzero hy0 hfit
  exact fits.member ⟨by omega,by omega,by omega,by omega⟩

lemma heavy (hw : 2 ≤ peak5 wt x) (hd : w ≤ D) (hi : i ≤ p7000)
    (hn : T+i ≤ n+1) (hwi : 2*i ≤ w) :
    used M F D w A B ss tt n ≤ units A B*points (D-i) (w-2*i) := by
  have hd' := Nat.mul_le_mul_left i (geo_pos (by omega : 1 ≤ peak5 wt x))
  have hw' := Nat.mul_le_mul_left i hw
  rw [Nat.mul_one] at hd'
  rw [mul_comm i 2] at hw'
  have hu := h.upper (d:=D-i) (j:=w-2*i) (a:=A) (b:=B) (inner:=⊥) hi hn bot_le
    (by omega) (by omega) (by omega) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by
      intro f hf g hg he
      rw [Submodule.mem_bot] at hg
      rw [hg,map_zero,mul_zero] at he
      exact (pack BaseField).injective (by simpa using he))
  exact (Nat.le_add_right _ _).trans hu

lemma late (hw : peak5 wt x = 1) (hd : w ≤ D) (hi : i ≤ p7000)
    (hn : T+i ≤ n+1) (ht : T+1 ≤ i) (hlt : i ≤ 2*(T+1)) (hwt : 2*(T+1) ≤ w) :
    used M F D w A B ss tt n + units A B*points (D-i) (w-2*(T+1)) ≤
      units A B*points (D-i) (w-i) := by
  have hd' := Nat.mul_le_mul_left i (geo_pos hw.ge)
  rw [Nat.mul_one] at hd'
  haveI : Module.Finite BaseField (box (D-i) (w-2*(T+1)) A B) := finite_box
  rw [show units A B*points (D-i) (w-2*(T+1)) =
      2*finrank BaseField (box (D-i) (w-2*(T+1)) A B) from
      (box_rank (by omega : w-2*(T+1) ≤ D-i)).symm]
  apply h.upper (i:=i) hi hn (sub_box le_rfl (by omega) le_rfl le_rfl)
    (by omega) (by omega) (by rw [hw,Nat.mul_one];omega)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  intro f hf g hg he
  by_cases hg0 : pack BaseField g = 0
  · rw [hg0,mul_zero] at he
    exact (pack BaseField).injective (by simpa using he)
  have hfit := fits_of (dense_sub hf)
  rw [he] at hfit
  obtain ⟨h₁,_,h₃,h₄⟩ := fits.pow_mul h.nonzero hg0 hfit
  refine h.miss hw hf (by omega) he
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans h₁) ?_
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans h₃)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _).trans h₄)
  have hu := (fits_of hg).2.1
  omega

lemma early (hw : peak5 wt x = 1) (hd : w ≤ D) (hi : i ≤ p7000)
    (hn : T+i ≤ n+1) (hT : T ≤ n) (hit : i ≤ T+1) (hwt : 2*(T+1) ≤ w) :
    used M F D w A B ss tt n + small D w A B (T+1) x ≤ large D w A B i x := by
  let δ := peak5 geo x
  let z := peak5 tagZ x
  let v := peak5 tagV x
  let d := D-i-off D w i δ
  have hδ : 1 ≤ δ := geo_pos hw.ge
  have hx : i*δ = i+i*(δ-1) := by
    conv => lhs;rhs;rw [←Nat.sub_add_cancel hδ]
    ring
  have hdi : i+off D w i δ ≤ i*δ := by unfold off;omega
  have hwd : w-i ≤ d := by unfold d off;omega
  have hdd : D ≤ d+i*δ := by unfold d;omega
  have hz := Nat.mul_le_mul_right z hit
  have hv := Nat.mul_le_mul_right v hit
  have hdd' := Nat.mul_le_mul_right δ hit
  by_cases ok : i*z ≤ A ∧ i*v ≤ B
  · have eq : large D w A B i x = units (A-i*z) (B-i*v)*points d (w-i) := by
      change (A+1-i*z)*(B+1-i*v)*_ = _
      rw [show A+1-i*z=A-i*z+1 by omega,show B+1-i*v=B-i*v+1 by omega]
    rw [eq]
    unfold small
    split
    · next hfit =>
      change (T+1)*δ + (w-2*(T+1)) ≤ D ∧ (T+1)*z ≤ A ∧ (T+1)*v ≤ B at hfit
      let l := D-(T+1)*δ
      let j := w-2*(T+1)
      have hl : j ≤ l := by unfold l j;omega
      have hld : l ≤ d := by unfold l d;omega
      haveI : Module.Finite BaseField (box l j (A-(T+1)*z) (B-(T+1)*v)) := finite_box
      change _ + units (A-(T+1)*z) (B-(T+1)*v)*points l j ≤ _
      unfold units
      rw [←box_rank hl]
      refine h.upper (i:=i) hi hn (sub_box hld (by unfold j;omega) (by omega) (by omega))
        hwd hdd (by rw [hw,Nat.mul_one];omega)
        (by change A ≤ A-i*z+i*z;omega) (by change B ≤ B-i*v+i*v;omega) ?_
      intro f hf g hg he
      obtain ⟨hg₁,hg₂,hg₃,hg₄⟩ := fits_of hg
      unfold l at hg₁
      unfold j at hg₂
      exact h.miss hw hf hT he (by change (T+1)*δ+_ ≤ _;omega) (by omega)
        (by change (T+1)*z+_ ≤ _;omega) (by change (T+1)*v+_ ≤ _;omega)
    · rw [add_zero]
      apply (Nat.le_add_right _ _).trans
      refine h.upper (i:=i) (inner:=⊥) hi hn bot_le hwd hdd (by rw [hw,Nat.mul_one];omega)
        (by change A ≤ A-i*z+i*z;omega) (by change B ≤ B-i*v+i*v;omega) ?_
      intro f hf g hg he
      rw [Submodule.mem_bot] at hg
      rw [hg,map_zero,mul_zero] at he
      exact (pack BaseField).injective (by simpa using he)
  have hu : denseRows M F D w A B ss tt n = ⊥ := by
    apply le_bot_iff.mp
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hn'
    obtain ⟨y,he⟩ := h.divides hf hi hn
    have hne : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hn')
    have hfit := fits_of (dense_sub hf)
    rw [he] at hfit
    obtain ⟨_,_,hz',hv'⟩ := fits.pow_mul h.nonzero (right_ne_zero_of_mul (he ▸ hne)) hfit
    exact ok ⟨(Nat.le_add_right (i*z) _).trans hz',(Nat.le_add_right (i*v) _).trans hv'⟩
  have hb : ¬ ((T+1)*peak5 geo x+(w-2*(T+1)) ≤ D ∧
      (T+1)*peak5 tagZ x ≤ A ∧ (T+1)*peak5 tagV x ≤ B) :=
    fun hy => ok ⟨hz.trans hy.2.1,hv.trans hy.2.2⟩
  unfold used small
  rw [hu,finrank_bot,mul_zero,if_neg hb,add_zero]
  exact Nat.zero_le _

end Side
end
end Koala7054.Layer.Two
