-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart212

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 370000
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
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem scale_cost (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (hle : highZ q ≤ H) : Pays M n E e A d S U q := by
  induction H using Nat.strong_induction_on generalizing q with
  | ind H ih =>
    apply pay_all _ hle
    intro r hir hH
    by_cases hy : r.natDegree = 0
    · exact pay_const hy
    by_cases hz : highZ r = 0
    · exact pay_fixed hz
    intro hne hM hw t g ht hr hcard
    by_cases hflat : fleck r = 0
    · have hp : p.Prime := Fact.out
      obtain ⟨b,hb⟩ := pull_back hflat hp.ne_zero
      have hh := pull_cost hb hp.one_lt (Nat.pos_of_ne_zero hz)
      obtain ⟨hwb,hdb⟩ := pull_fit hb hp.pos hw
      have hnb : b ≠ 0 := by
        intro h
        rw [h,Polynomial.map_zero] at hb
        exact hne hb.symm
      let u := frobenius F p
      have hi : Function.Injective u := frobenius_inj F p
      have htu := ht.relabel u hi
      have hrt : Rooted b (t.image u) (g ∘ Function.invFun u) := by
        intro z hzt
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hzt
        rw [Function.comp_apply,Function.leftInverse_invFun hi]
        change eval (g x) (specialize b (x^p)) = 0
        rw [pull_eval hb]
        exact hr x hx
      have hu := ih (highZ b) (hh.trans_le hH) (q:=b) le_rfl hnb
        (hdb.le.trans hM) hwb htu hrt (by rwa [card_image_of_injective _ hi])
      rw [card_image_of_injective _ hi,hdb] at hu
      exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.le) _)
    have hm := Nat.pos_of_ne_zero hy
    have hmp : r.natDegree < p :=
      hM.trans_lt hc.fac
    exact (scale_flat hc hn ht hr rfl hm hM hw (highZ_le.mp le_rfl)
      (test_y hir hm hmp) (test_z hir hm hflat) hcard).trans (Nat.le_add_right _ _)
theorem scale_bound (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (hq : q ≠ 0) (hM : q.natDegree ≤ M) (hx : Fit q E d)
    (hz : ∀ i, narrow (q.coeff i) H)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H + M*(A-d) := by
  have h := highZ_le.mpr hz
  have ht' := scale_cost hc hn h hq hM hx ht hr hcard
  exact ht'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hM))
end Koala73.Polar
end
end
