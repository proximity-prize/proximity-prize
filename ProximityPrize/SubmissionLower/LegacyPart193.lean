-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart192

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 310000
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
def slope (q : Aj) (f : F → F[X]) (z : F) := (derivative (specialize q z)).eval (f z)
theorem make_top (h : Fit q E d) (hm : 0 < q.natDegree)
    (ht : Rooted q s f) (hd : ∀ z ∈ s, (f z).natDegree ≤ d)
    (hc : ∀ z ∈ s, slope q f z ≠ 0 → (slope q f z).eval c ≠ 0) :
    Top (shift E d (C c) q) s (fun z => warp d c (f z)) d := by
  intro z hz he
  have hh : Fit (specialize q z) E d := h.mapping (evalRingHom z)
  have h' := h.shifting (C c)
  have hf : Fit (specialize (fleck (shift E d (C c) q)) z) E d :=
    h'.fleck_ok.mapping (evalRingHom z)
  refine (hf.eval_le (warp_deg (hd z hz))).trans ?_
  have hnd := (shift_deg (q:=q) (c:=C c) (E:=E) (d:=d)).symm
  obtain ⟨_,hs,_⟩ := spec_deg rfl (hm.trans_eq hnd) he
  have hn := dy_not_zero hs ((ht.move h hd c) z hz)
  rw [spec_shift,hh.eval_dy (hd z hz)] at hn
  rw [spec_shift]
  exact hh.top_deg (hd z hz) (hc z hz (fun hx => hn (by rw [← slope,hx,warp_zero])))
variable [Fintype F] [CharP F p]
theorem flat_bill (hc : Cap F p M n E e) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let t := resultant q (derivative q) m m * resultant q (fleck q) m m
  have ht' : t.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  obtain ⟨c,hcs,hc₁,hc₂⟩ := choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
    ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
  obtain ⟨S',U',hS',hU',htm⟩ := ht.move hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := (hx.shifting (C c)).limit
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [t] at hc₁
  rw [eval_mul] at hc₁
  refine bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂)
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar
end
end
