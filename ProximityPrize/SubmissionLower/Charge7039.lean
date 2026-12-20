import ProximityPrize.SubmissionLower.Mutual7044
import ProximityPrize.SubmissionLower.Unshift7044
import ProximityPrize.SubmissionLower.SpinCost7039
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

open Koala7000.MiddleBanks (BankRow)

def linBound (c : ℤ) (lo hi : ℕ) := max (c*lo) (c*hi)

lemma linBound_le (c : ℤ) {lo i hi : ℕ} (h : lo ≤ i) (h' : i ≤ hi) :
    c*(i : ℤ) ≤ linBound c lo hi := by
  by_cases hn : c ≤ 0
  · exact (mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr h) hn).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h') (le_of_not_ge hn)).trans (le_max_right _ _)

def coeffA (y : Box) (s t : ℕ) : ℤ := 10 * (y.d+1:ℤ) + 93 * mix y s t
def coeffD (y : Box) (t : ℕ) : ℤ := 10 * (zht y + y.r) + 93 * zht y * t
def coeffR (y : Box) (s t : ℕ) : ℤ :=
  10 * (y.d - (y.r : ℤ)) + 93 * zht y * (s - (t : ℤ))

def slack (c : Tariff) (y : Box) (s t D l h : ℕ) : ℤ :=
  linBound (coeffD y t - c.D) 1 D + linBound (coeffR y s t - c.R) 1 2 +
  linBound (2130706433 * coeffA y s t - c.V) l h +
  linBound (coeffA y s t - 10) 0 490

lemma fits {c : Tariff} {x y : Box} {s t D l h : ℕ}
    (hc : slack c y s t D l h ≤ 0) (hd : 1 ≤ x.d) (hd' : x.d ≤ D)
    (hr : 1 ≤ x.r) (hr' : x.r ≤ 2) (hl : l ≤ x.a) (hh : x.a ≤ h) (hb : x.b ≤ 490) :
    flatFee (rev x) y s t ≤ bill c x := by
  rw [← sub_nonpos]
  have he : flatFee (rev x) y s t - bill c x =
      (coeffD y t - c.D) * x.d + (coeffR y s t - c.R) * x.r +
      (2130706433 * coeffA y s t - c.V) * x.a + (coeffA y s t - 10) * x.b := by
    simp only [rev,flatFee,bill,coeffD,coeffR,coeffA,zht,mix]
    ring
  rw [he]
  exact le_trans (add_le_add (add_le_add (add_le_add (linBound_le _ hd hd') (linBound_le _ hr hr'))
    (linBound_le _ hl hh)) (linBound_le _ (Nat.zero_le _) hb)) hc

def Device.target (q : Device) (d : ℕ) : Box :=
  ⟨q.r.D + q.r.u * (d-1),q.r.w,q.A + q.r.u*490,q.r.A⟩

def spanD (d : ℕ) := d + (d-1)
def totalD (q : Device) (d : ℕ) := spanD d + (q.target d).d - 2
def slopeD (q : Device) := q.r.w+1

def combined (q : Device) :=
  q.r.u ≤ q.m ∧ q.r.u ≤ q.r.g ∧ q.r.u ≤ q.r.t ∧ q.r.u < p7000 ∧
  q.r.w ≤ q.m+q.r.g ∧ q.m+q.r.g < p7000

instance (q : Device) : Decidable (combined q) := by unfold combined;infer_instance

def passes (q : Device) (c : Tariff) (d a0 l h : ℕ) : Prop :=
  let y := q.target d
  let s := totalD q d
  let t := slopeD q
  (q.r.u ≤ q.m ∨ q.A < (q.m+1)*a0) ∧
  (q.r.w ≤ q.r.g ∨ q.r.A < (q.r.g+1)*l ∨ combined q) ∧
  t ≤ s ∧ s ≤ 468 ∧ t ≤ 80 ∧
  y.d*490+spanD d*y.a < p7000 ∧
  slack c y s t (spanD d) l h ≤ 0

instance (q : Device) (c : Tariff) (d a0 l h : ℕ) : Decidable (passes q c d a0 l h) := by
  unfold passes;dsimp only;infer_instance

def seen (q : Device) (pts : (Fin 4 → BaseField) → Prop) :=
  Supply q.r.D q.r.t q.r.u q.r.w q.A q.r.A q.m q.r.g pts

def sample {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K} (F : P1.FamilyAt 179002 M Γ)
    (J : Fin 4 → BaseField) : Prop := ∃ γ ∈ Γ, J = jetPoint M F γ

theorem device_count {u del} (M : P1.ModelAt 35211 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179002 M Γ) (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 4040)
    {q : Device} {c : Tariff} {p f : Poly4} {d a a0 l h : ℕ}
    (hp : Pencil p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ 490)
    (hcheck : passes q c d a0 l h) (hsup : seen q (sample M F))
    (hi : Irreducible f) (hsize : box f ≤ ⟨spanD d,2,490,490⟩)
    (hr : 1 ≤ (box f).r) (hb : 1 ≤ (box f).a) (hz : 1 ≤ (box f).b) (hl : l ≤ (box f).a) (hh : (box f).a ≤ h)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (spin (jetPoint M F γ)) f = 0)
    (hv' : ∀ γ ∈ Δ, eval (jetPoint M F γ) p = 0) :
    10 * (Δ.card : ℤ) ≤ bill c (box f) := by
  obtain ⟨hfirst,hforce,ht,hs1,ht1,hsep,hcost⟩ := hcheck
  have hsm : (box f).a < p7000 := hsize.2.2.1.trans_lt (by decide : 490 < p7000)
  obtain ⟨Q,hcq,hvQ,i,hei,hnd⟩ : ∃ Q : Poly4,
      box Q ≤ ⟨q.r.D + q.r.u*(d-1),q.r.w,q.r.A,q.A+q.r.u*a⟩ ∧
      (∀ J, sample M F J → eval J p = 0 → ∀ j ≤ q.r.g, eval (spin J) (hasseZ4 j Q) = 0) ∧
      ∃ i ≤ q.r.g, ¬f ∣ hasseZ4 i Q := by
    by_cases hjoin : combined q
    · obtain ⟨hm,hg,hu,hp',hw,hs'⟩ := hjoin
      obtain ⟨Q,hb',hv',hnd⟩ := hp.joint_escape (by omega)
        (by rw [ha];exact hmax.trans_lt (by decide)) hi hr hb hsup hm hg hu hp' hw hs' hz
          (hsize.2.2.2.trans_lt (by decide : 490 < p7000))
      exact ⟨Q,hb',hv',escape (fun e => hnd (by rw [e];exact dvd_zero _)) hi hb hsm hnd⟩
    obtain ⟨Q,hQ,hcq,hvQ⟩ := hp.partner ha hp0 (hmax.trans_lt (by decide)) hsup
      (hfirst.imp_right fun h => h.trans_le (Nat.mul_le_mul_left _ hmin))
    refine ⟨Q,hcq,hvQ,cut hi hb hsm hQ hcq (g := q.r.g) ?_⟩
    rcases hforce with hw | hw | hw
    · exact Or.inl ((Nat.lt_succ_of_le hw).trans_le (Nat.le_mul_of_pos_right _ hr))
    · exact Or.inr (hw.trans_le (Nat.mul_le_mul_left _ hl))
    · exact (hjoin hw).elim
  have hg := (box_hasse i Q).trans hcq
  have hcg : box (reflectSeed (hasseZ4 i Q)) ≤ q.target d := by
    rw [box_reflect]
    exact ⟨hg.1,hg.2.1,hg.2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmax) _),hg.2.2.1⟩
  refine le_trans ?_ (fits hcost (hr.trans (Box.rd f)) hsize.1 hr hsize.2.1 hl hh hsize.2.2.2)
  refine pairEstimate M F hlo hhi (reflect_irr hi) (reflect_nd hnd) (reflect_bound f) hcg
    (Box.rd f) ht hs1 ht1 (le_trans (Nat.le_add_left 1 q.r.w) ht) ?_ ?_
    (hsize.2.2.2.trans_lt (by decide : 490 < p7000)) ?_ hs ?_ ?_
  · have hle : (box f).d ≤ spanD d := hsize.1
    simp only [rev,totalD];omega
  · have hle : (box f).r ≤ 2 := hsize.2.1
    simp only [rev,Device.target,slopeD];omega
  · exact (Nat.add_le_add (Nat.mul_le_mul_left _ hsize.2.2.2)
      (Nat.mul_le_mul_right _ hsize.1)).trans_lt hsep
  · intro γ hγ;rw [reflect_eval];exact hv γ hγ
  · intro γ hγ;rw [reflect_eval];exact hvQ _ ⟨γ,hs hγ,rfl⟩ (hv' γ hγ) i hei

end
end Koala7039.Projection
