-- PairArchive
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.BevelTangent
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Banner
open Finset Module MvPolynomial Raw
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}

variable {π : Labels k →ₗ[k] Labels k}

variable {j : ℕ} {α β : k}
theorem local_bound [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : j ≤ H.totalDegree+Raw.index H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w w d n).map
      (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    h.size h.width hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w w d n) phys_le
  have hl := h.localFee j hH
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)

variable [Fintype ι]
theorem pair_reserve [CharP k 2130706433] (h : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hH : ∀ i,μ i ≤ H.totalDegree+Raw.index H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w w d n ≤ 262144*δ+finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => local_bound h (hH i) (hp i) d n

theorem pair_archive (hh : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserve pin msg μ H a w d n)+
        finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
      finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
    (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
  have h₄ := h₃ (fun P hP => stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
  have h₅ := h₄ hh
  rw [←palette_dim]
  exact h₅

variable [CharP k 2130706433]
theorem pair_surplus (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := pair_reserve hM hh hf hc (131071+h) (n+h*a)
  have h₆ := pair_archive hcan hD hM.size hM.width hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem pair_witness (hh : ∀ i,μ i ≤ H.totalDegree+Raw.index H)
    (hcan : ∀ P : Labels k,LC H * P ∈ atPole D a ↔ P ∈ atPole D a) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hp : ∀ P ∈ rack k l a w,π P ∈ rack k l a w)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hn : Raw.altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ 0 <
      credit l a w H.totalDegree (Raw.index H) n (Raw.altitude (131071+D.natDegree) H) D.natDegree) :
    ∃ P ∈ archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree)
      (n+D.natDegree*a), ¬LC H ∣ P := by
  let V := archive pin msg (fun i => m-e*μ i) H D π l a w (131071+D.natDegree) (n+D.natDegree*a)
  have h := pair_surplus hh hcan hD ha hw hl hp hf hc hM hn hg
  rw [Nat.mul_zero,zero_add] at h
  by_contra! hp
  have hs := layer_stop (V:=V) (H:=H) (r:=0) archive_le (fun P hP => hp P hP.1)
  rw [layer_start archive_le] at hs
  exact h.not_ge hs

theorem cancel_pair_pole (hH : Raw.Atom R H) (hG : Raw.Atom R G) (hD : D ≠ 0) (P : Labels k) :
    LC (H*G) * P ∈ atPole D a ↔ P ∈ atPole D a := by
  rw [map_mul,mul_assoc,pole_cancel hH hD,pole_cancel hG hD]

theorem archive_factor (hh : H ≠ 0) (hg : G ≠ 0)
    (ha : H.totalDegree+G.totalDegree≤a) (hw : Raw.index H+Raw.index G≤w)
    (hP : P ∈ archive pin msg μ (H*G) D π l a w d n) :
    P ∈ archive pin msg μ H D π l a w d n := by
  obtain ⟨hb,Q,hq,he⟩ := in_archive.mp hP
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hb,LC G*Q,?_,?_⟩
  · intro F hF
    obtain ⟨h₁,h₂⟩ := in_reserve.mp hF
    refine in_reserve.mpr ⟨h₁,fun i => ?_⟩
    obtain ⟨W,hW⟩ := h₂ i
    exact ⟨G*W,by rw [←mul_assoc];exact hW⟩
  · rw [totalDegree_mul_of_isDomain hh hg,Raw.index_mul hh hg,←Nat.sub_sub,←Nat.sub_sub] at hq
    exact stretch (H:=G) (full_box.mpr ⟨le_rfl,le_rfl⟩) (by omega) (by omega) hq
  · rwa [←mul_assoc,←map_mul]
end Aster71.Banner
end
