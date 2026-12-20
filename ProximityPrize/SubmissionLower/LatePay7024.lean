import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! Summing a sequence of coordinate prices on decreasing sets of primes. -/

namespace Koala7024
open Finset
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Cascade26A
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open scoped Classical

noncomputable section

def volume (S : Finset Poly4) : Class4 := mass S (fun _ => 1)

lemma coord_vol (S : Finset Poly4) (hs : ∀ p ∈ S, p ≠ 0) (i : Fin 5) :
    coord5 (volume S) i = ∑ p ∈ S, coord5 (exactClass4 p) i := by
  simp only [volume,coord_mass S _ hs,one_mul]

lemma fee_vol (S : Finset Poly4) (hs : ∀ p ∈ S, p ≠ 0) (r : Rate) :
    fee r (volume S) = ∑ p ∈ S, fee r (exactClass4 p) := by
  simp only [volume,fee_mass S _ hs,one_mul]

lemma vol_ch (S : Finset Poly4) : Chamber4 (volume S).1 := chamber4_exactClass4 _

lemma vol_single {S : Finset Poly4} (hs : ∀ p ∈ S, p ≠ 0) {p} (hp : p ∈ S) :
    leClass4 (exactClass4 p) (volume S) := mass_single hs hp le_rfl

lemma vol_mono {S T : Finset Poly4} (ht : ∀ p ∈ T, p ≠ 0) (h : S ⊆ T) :
    leClass4 (volume S) (volume T) := by
  refine of_coord_le fun i => ?_
  rw [coord_vol _ (fun p hp => ht p (h hp)),coord_vol _ ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

lemma vol_diff {S E : Finset Poly4} (hs : ∀ p ∈ S, p ≠ 0) (he : E ⊆ S)
    (i : Fin 5) : coord5 (volume (S \ E)) i + coord5 (volume E) i = coord5 (volume S) i := by
  rw [coord_vol _ (fun p hp => hs p (Finset.mem_sdiff.mp hp).1),
    coord_vol _ (fun p hp => hs p (he hp)),coord_vol _ hs,Finset.sum_sdiff he]

private lemma step_total (L : Poly4 → ℕ) (S T : Finset Poly4) (hT : T ⊆ S)
    (a b : Rate) (hc : ∀ p ∈ S \ T, L p ≤ fee b (exactClass4 p))
    (hs : ∀ p ∈ S, p ≠ 0) {c : Class4} (hb : leClass4 (volume S) c) :
    (∑ p ∈ S, L p) + fee (fun i => max (a i) (b i)) (volume T) ≤
      (∑ p ∈ T, L p) + fee a (volume S) + fee (diff a b) c := by
  let r : Rate := fun i => max (a i) (b i)
  have hta : fee r (volume T) = ∑ p ∈ T, fee r (exactClass4 p) :=
    fee_vol T (fun p hp => hs p (hT hp)) r
  have hsa : fee r (volume S) = ∑ p ∈ S, fee r (exactClass4 p) := fee_vol S hs r
  have hsd : (∑ p ∈ S \ T, L p) ≤ ∑ p ∈ S \ T, fee r (exactClass4 p) :=
    Finset.sum_le_sum fun p hp => (hc p hp).trans
      (fee_mono (fun i => le_max_right (a i) (b i)) (leClass4_refl _))
  have heq : r = fun i => a i + diff a b i := by
    funext i
    unfold r diff
    omega
  have hfee : fee r (volume S) ≤ fee a (volume S) + fee (diff a b) c := by
    rw [heq, fee_add]
    exact Nat.add_le_add_left (fee_mono (fun _ => le_rfl) hb) _
  have ha := Finset.sum_sdiff (f := L) hT
  have hf := Finset.sum_sdiff (f := fun p => fee r (exactClass4 p)) hT
  change (∑ p ∈ S, L p) + fee r (volume T) ≤ _
  omega

/-- The sets are nested, with p leaving when the corresponding donor
supplies a partner. Only the increase over the previous price is charged
against the currently available degree. -/
lemma late_pay (W : WindowCert) (e : Reserve) (L : Poly4 → ℕ) (S : ℕ → Finset Poly4)
    (hsub : ∀ j < 5, S (j+1) ⊆ S j)
    (hs : ∀ j ≤ 5, ∀ p ∈ S j, p ≠ 0)
    (hb : ∀ j ≤ 5, leClass4 (volume (S j)) (remaining W e j))
    (hl : ∀ j < 5, ∀ p ∈ S j \ S (j+1), L p ≤ fee (laterRate W e j) (exactClass4 p))
    (ht : ∀ p ∈ S 5, L p ≤ fee (terminalRate W e) (exactClass4 p)) :
    (∑ p ∈ S 0, L p) ≤
      order W * fee ((pricing W).early (firstCap W e)) (volume (S 0)) + tailFee W e := by
  have hprev : ∀ j ≤ 5,
      (∑ p ∈ S 0, L p) + fee (prefixRate W e j) (volume (S j)) ≤
      (∑ p ∈ S j, L p) + fee (prefixRate W e 0) (volume (S 0)) + increment W e j := by
    intro j
    induction j with
    | zero => intro; rw [increment,add_zero]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hi := step_total L (S j) (S (j+1)) (hsub j hj) (prefixRate W e j)
        (laterRate W e j) (hl j hj) (hs j (by omega)) (hb j (by omega))
      rw [increment, show prefixRate W e (j+1) = (fun i => max (prefixRate W e j i) (laterRate W e j i)) from rfl]
      omega
  have hp := hprev 5 le_rfl
  have he := step_total L (S 5) ∅ (Finset.empty_subset _) (prefixRate W e 5)
    (terminalRate W e) (by simpa only [Finset.sdiff_empty] using ht) (hs 5 le_rfl) (hb 5 le_rfl)
  rw [Finset.sum_empty] at he
  have hfirst : fee (prefixRate W e 0) (volume (S 0)) =
      order W * fee ((pricing W).early (firstCap W e)) (volume (S 0)) := by
    rw [prefixRate,fee_scale]
  unfold tailFee
  omega

end
end Koala7024
