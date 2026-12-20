import ProximityPrize.SubmissionLower.LiftConj7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftTang7049 : CommRing Poly5 := inferInstance


open Koala7000.FloorBeforeFrob (specFrob)

variable {p q : Jets5} {W : Ideal Jets5} {S : Ideal Poly4}

def fall : Jets5 →+* Poly4 := specFrob.comp (pack BaseField).symm.toAlgHom.toRingHom

lemma fall_pack (f : Poly5) : fall (pack BaseField f) = specFrob f := by
  change specFrob ((pack BaseField).symm (pack BaseField f)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma fall_base (p : Poly4) : fall (base p) = p := by
  rw [base,fall_pack]
  exact Polynomial.eval_C

lemma sheet_iff (f : Jets5) : f ∈ sheet S ↔ fall f ∈ S := by
  obtain ⟨h,rfl⟩ := (pack BaseField).surjective f
  rw [sheet_mem,fall_pack]
  rfl

lemma fall_x (i : Fin 4) : fall (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simpa only [base,pack_C,rename_X] using fall_base (MvPolynomial.X i)

lemma fall_v : fall (MvPolynomial.X 4) = powZ p7000 := by
  rw [← pack_X,fall_pack]
  exact Polynomial.eval_X

lemma fall_d (i : Fin 4) (f : Jets5) :
    fall (pderiv i.castSucc f) = pderiv i (fall f) := by
  have hx (j : Fin 5) : fall (pderiv i.castSucc (MvPolynomial.X j)) =
      pderiv i (fall (MvPolynomial.X j)) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change fall (pderiv i.castSucc (MvPolynomial.X 4)) = pderiv i (fall (MvPolynomial.X 4))
      rw [fall_v,pderiv_X_of_ne (show (4 : Fin 5) ≠ i.castSucc by
        exact (Fin.castSucc_ne_last i).symm),map_zero,powZ,Derivation.leibniz_pow]
      rw [nsmul_eq_mul,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
        CharP.cast_eq_zero BaseField p7000,map_zero,zero_mul]
    · rw [fall_x]
      by_cases h : j = i
      · subst j; simp
      · rw [pderiv_X_of_ne (show j.castSucc ≠ i.castSucc from fun hh => h (Fin.castSucc_injective 4 hh)),map_zero,pderiv_X_of_ne h]
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : fall (MvPolynomial.C c) = MvPolynomial.C c := by
      simpa only [base,pack_C,rename_C] using fall_base (MvPolynomial.C c)
    rw [hc,pderiv_C,pderiv_C,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul fall,pderiv_mul,pderiv_mul,map_add fall,map_mul fall,map_mul fall,hf,hx]

def tang5 (p : Jets5) : Derivation BaseField Jets5 Jets5 :=
  pderiv 3 p • (pderiv 2 : Derivation BaseField Jets5 Jets5) -
  pderiv 2 p • (pderiv 3 : Derivation BaseField Jets5 Jets5)
def tang4 (p : Poly4) : Derivation BaseField Poly4 Poly4 :=
  pderiv 3 p • (pderiv 2 : Derivation BaseField Poly4 Poly4) -
  pderiv 2 p • (pderiv 3 : Derivation BaseField Poly4 Poly4)

lemma tang5_eq (p f : Jets5) :
    tang5 p f = pderiv 3 p * pderiv 2 f - pderiv 2 p * pderiv 3 f := by simp [tang5]
lemma tang4_eq (p f : Poly4) :
    tang4 p f = pderiv 3 p * pderiv 2 f - pderiv 2 p * pderiv 3 f := by simp [tang4]

lemma fall_tang (p f : Jets5) : fall (tang5 p f) = tang4 (fall p) (fall f) := by
  rw [tang5_eq,map_sub,map_mul,map_mul,tang4_eq,←fall_d,←fall_d,←fall_d,←fall_d]
  rfl

lemma Branch.tang (b : Branch p q W) {f : Jets5} (h : f ∈ W) (hv : pderiv 4 f ∈ W) :
    tang5 p f ∈ W := by
  have hh := b.stable 2 h
  rw [follow_eq] at hh
  have h' : pderiv 4 q * tang5 p f ∈ W := by
    rw [tang5_eq,show pderiv 4 q * (pderiv 3 p * pderiv 2 f - pderiv 2 p * pderiv 3 f)
      = pderiv 3 p * pderiv 4 q * pderiv 2 f - pderiv 2 p * pderiv 4 q * pderiv 3 f by ring]
    exact (W.sub_mem_iff_left (W.mul_mem_left _ hv)).mp hh
  exact (b.hw.isPrime.mem_or_mem h').resolve_left b.qv

lemma commute_tang (h : pderiv 4 p = 0) :
    Function.Commute (pderiv 4 : Jets5 → Jets5) (tang5 p) := by
  intro f
  rw [tang5_eq,tang5_eq,map_sub,pderiv_mul,pderiv_mul,pderiv_comm 4 3 p,pderiv_comm 4 2 p,
    h,map_zero,map_zero,pderiv_comm 4 2 f,pderiv_comm 4 3 f]
  ring

lemma Branch.tang_iter (b : Branch p q W) (i : ℕ) (f : Jets5)
    (h : ∀ j ≤ i, (pderiv 4)^[j] f ∈ W) : (tang5 p)^[i] f ∈ W := by
  induction i generalizing f with
  | zero => exact h 0 le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro j hj
    rw [(commute_tang b.pa).iterate_left j _]
    apply b.tang (h j (Nat.le_succ_of_le hj))
    rw [← Function.iterate_succ_apply' (pderiv 4 : Jets5 → Jets5) j f]
    exact h (j+1) (Nat.succ_le_succ hj)


end
end Koala7049.Lift
