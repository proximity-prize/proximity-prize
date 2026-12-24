-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart196

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [Fintype F]
def Pays (M n E e A d : ℕ) (S : Finset F) (U : F[X]) (q : Aj) : Prop :=
  q ≠ 0 → q.natDegree ≤ M → Fit q E d →
    ∀ {s : Finset F} {f : F → F[X]}, Instance S U f s A d → Rooted q s f →
      n + 4*M*E + s.card*E < Fintype.card F →
      s.card*(A-d) ≤ priceTag M e (A-d)*highZ q + q.natDegree*(A-d)
theorem pay_const (hm : q.natDegree = 0) : Pays M n E e A d S U q := by
  intro hn _ _ s f _ hr _
  have hv := constant_label hn hm hr
  apply le_trans (Nat.mul_le_mul_right _ hv)
  rw [mul_comm]
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_right
  rw [priceTag]
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
theorem pay_fixed (hm : highZ q = 0) : Pays M n E e A d S U q := by
  intro hn _ _ s f ht hr _
  exact (Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem pay_mul (hb : Pays M n E e A d S U b) (hq : Pays M n E e A d S U q) :
    Pays M n E e A d S U (b*q) := by
  intro hn hM hw s f ht hr hcard
  obtain ⟨hb',hq'⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul hb' hq'] at hM ⊢
  let P₁ := fun z => (specialize b z).eval (f z) = 0
  let a := s.filter P₁
  let v := s.filter fun z => ¬P₁ z
  have ha : a ⊆ s := filter_subset _ _
  have hv : v ⊆ s := filter_subset _ _
  have h₁ : Rooted b a f := fun z hz => (mem_filter.mp hz).2
  have h₂ : Rooted q v f := by
    intro z hz
    have h := hr z (hv hz)
    rw [specialize,Polynomial.map_mul,eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
  have hc {t : Finset F} (hs : t ⊆ s) : n + 4*M*E + t.card*E < Fintype.card F :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right E (card_le_card hs)) _).trans_lt hcard
  have h₁' := hb hb' (by omega) (hw.factor hn (dvd_mul_right _ _))
      (ht.subset ha) h₁ (hc ha)
  have h₂' := hq hq' (by omega) (hw.factor hn (dvd_mul_left _ _))
      (ht.subset hv) h₂ (hc hv)
  have hs : a.card + v.card = s.card := card_filter_add_card_filter_not ..
  rw [← hs,add_mul,highZ_mul hb' hq',mul_add,add_mul]
  omega
theorem pay_all {H : ℕ}
    (h : ∀ r : Aj, Irreducible r → highZ r ≤ H → Pays M n E e A d S U r)
    (hle : highZ q ≤ H) : Pays M n E e A d S U q := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact pay_const natDegree_zero
  | unit u hu =>
    apply pay_const
    obtain ⟨x,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact natDegree_C _
  | mul a i ha hi ih =>
    rw [highZ_mul hi.ne_zero ha] at hle
    exact pay_mul (h i hi (by omega)) (ih (by omega))
end Koala73.Polar
end
end
