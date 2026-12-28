import ProximityPrize.SubmissionLower.RevisedCheap
import ProximityPrize.SubmissionLower.RevisedQuartzFinish
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
/-- Any nonconstant slope occupies at least one unit of the total degree. -/
theorem slope_degree (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (Quartz72.jet_index he)

theorem quartic_rest (q : Input r g Γ B₁ V₁ J a s)
    (pk : Agreement g s Γ h) (hh : h ≤ 5460) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hx₅ : jetDegree G ≤ 5) (hz₀ : 4 < jetDegree G → degreeOf 3 G = 0)
    (hv : degreeOf 1 G ≤ 1) (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7)
    (hc : Counts g Δ G) (b : ℕ) (hb₀ : 4 ≤ b) (hd : degreeOf 3 G ≤ b) :
    Δ.card ≤ 392000*(Soft.Twist.p*b+30100)+296000000000 := by
  by_cases hl : degreeOf 1 G = 0
  · have hu := scalar q hs hn ((Quartz72.degree0_jetDegree G).trans hx₅) hl ha hb hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  by_cases hg0 : degreeOf 3 G = 0
  · have hu := active q pk hh hs ((Quartz72.degree0_jetDegree G).trans hx₅)
      (show degreeOf 1 G = 1 by omega) ha hg0 hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  have hx : jetDegree G ≤ 4 := le_of_not_gt (fun h => hg0 (hz₀ h))
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb hd
  let A := Δ.filter (fun z => eval (Quartz72.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) W = 0)
  have hA : A.card ≤ 296000000000 := by
    have h₃ := slope_degree H
    have hE : Quartz72.seedDegree W ≤ 14914945356 := by
      unfold Quartz72.seedDegree Soft.Twist.p
      omega
    have h₀ := q.value_small ((filter_subset ..).trans hs) hw
      ((Quartz72.degree0_jetDegree W).trans (show jetDegree W ≤ 3 by omega))
      (by omega) (by unfold Soft.Twist.p;omega) hE (by decide) (by decide)
      (fun _ hz => (mem_filter.mp hz).2) (Γ:=A)
    omega
  have hc' : Counts g U H := by
    intro z hz
    have hz' := hc z (mem_filter.mp hz).1
    rw [map_mul] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (mem_filter.mp hz).2
  have hT : U.card ≤ 392000*(Soft.Twist.p*b+30100) := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · refine (active q pk hh hsub ((Quartz72.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans ?_
      unfold Soft.Twist.p
      omega
    exact q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg) (by omega) hc'
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_narrow (hn : F ≠ 0) (hs : Slim F)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · change Quartz71.jetDegree (offset (moveSeeds w₀) G) ≤ _
    rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  change eval (Quartz71.point g z) (offset (moveSeeds w₀) G) = 0
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end


section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical

def movingFee (F : R) : ℚ :=
  444/100*staticFee slots F + 635/10000*wt (seedF slots 1) F

theorem movingFee_nonneg (F : R) : 0 ≤ movingFee F :=
  add_nonneg (mul_nonneg (by norm_num) (area_pos _ _)) (by positivity)

def fourBill (b : ℕ) := 392000*(Soft.Twist.p*b+30100)+296000000000

structure Available (F : R) (pay loss : ℚ) : Prop where
  nonneg : 0 ≤ pay
  tiny : 617000000000000 ≤ loss
  fourth : (fourBill 4 : ℚ) ≤ pay*(2055/1000)+loss
  fifth : (fourBill 5 : ℚ) ≤ pay*(2373/1000)+loss
  sixth : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 6 ≤ wt (seedF slots 1) F → (fourBill 6 : ℚ) ≤ pay*(2435/1000)+loss
  seventh : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 7 ≤ wt (seedF slots 1) F → (fourBill 7 : ℚ) ≤ pay*(2499/1000)+loss

theorem Available.bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R} {pay loss : ℚ} (h : Available F pay loss)
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ) (hn : F ≠ 0)
    (ht : Slim F) (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_narrow hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  have small : Δ.card ≤ 617000000000000 → (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : Quartz72.seedDegree q ≤ 72500000000 := by unfold Quartz72.seedDegree Soft.Twist.p;omega
    have h₁ := u.value_small hs hq ((Quartz72.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    apply small
    omega
  by_cases h3 : wt (jetF slots) F ≤ 3
  · apply small
    refine (u.general_cubic hs (E := 63921230000) (by decide) hq
      (hu.trans_lt (by decide)) (hx.trans h3) (hy.trans ht.y) ?_ hc).trans (by decide)
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  obtain ⟨hx',hb',ha',hz'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have pk : Ruling.Tuned.Agreement g w Γ (B.natDegree-a) :=
    ⟨r,B,V,J,a,u.toChord,u.hits,by have := u.lower;omega⟩
  have t := Ruling.Tuned.Quill.quartic_rest u pk (by have := u.upper;omega) hs hq (hx.trans hx')
    (fun h => Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
    (hy.trans ht.y) (ha.trans ha') (hb.trans hb') hc
  have payAt (b : ℕ) (s : ℚ) (hl : 4 ≤ b) (hd : degreeOf 3 q ≤ b)
      (hp : (fourBill b:ℚ) ≤ pay*s+loss) (hf : s ≤ movingFee F) :
      (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    have ht : Δ.card ≤ fourBill b := t b hl hd
    exact (Nat.cast_le.mpr ht).trans (hp.trans
      (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
  by_cases h₇ : 7 ≤ wt (seedF slots 1) F
  · apply payAt 7 _ (by decide) (by omega) (h.seventh (by omega) (by omega) h₇)
    have hi : (7:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₇
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₆ : 6 ≤ wt (seedF slots 1) F
  · apply payAt 6 _ (by decide) (by omega) (h.sixth (by omega) (by omega) h₆)
    have hi : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₆
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₅ : 5 ≤ wt (seedF slots 1) F
  · apply payAt 5 _ (by decide) (by omega) h.fifth
    have hi : (5:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₅
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  apply payAt 4 _ (by decide) (by omega) h.fourth
  rw [movingFee,staticFee,area_formula]
  linarith only [hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
end Iris71.Geo.DivisorBox
end
end
