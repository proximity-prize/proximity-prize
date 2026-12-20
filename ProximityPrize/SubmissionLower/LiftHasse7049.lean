import ProximityPrize.SubmissionLower.LiftPack7049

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

local instance ringLiftHasse7049 : CommRing Poly5 := inferInstance

open Koala7000.FloorBeforeFrob (specFrob hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
  hasseZ4_zero hasseZ5_add hasseZ5_smul hasseDeriv_hasseZ5_comm specFrob_hasCap4 hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
variable {p q : Jets5} {W : Ideal Jets5} {S : Ideal Poly4} {w m g d t u a b : ℕ} {F : Poly5}
/-- The ordinary seed derivative of a Hasse coefficient shifts the index. -/
lemma zstep (i : ℕ) (q : Poly4) :
    pderiv 3 (hasseZ4 i q) = (↑(i+1 : ℕ) : Poly4) * hasseZ4 (i+1) q := by
  ext m
  rw [coeff_pderiv,coeff_hasseZ4,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
    coeff_C_mul,coeff_hasseZ4,add_assoc,← Finsupp.single_add,add_comm 1 i,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,← add_assoc]
  have he : (m 3 + 1) * (m 3 + i + 1).choose i =
      (m 3 + i + 1).choose (i+1) * (i+1) := by
    have h1 := Nat.add_one_mul_choose_eq (m 3+i) i
    have h2 := Nat.choose_mul_succ_eq (m 3+i) i
    rw [show m 3 + i + 1 - i = m 3 + 1 by omega] at h2
    rw [← h1, mul_comm, ← h2,mul_comm]
  have he' := congrArg (fun n : ℕ => (n : BaseField)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination (q.coeff (m + Finsupp.single 3 (i+1))) * he'


lemma slice_mono (a : Poly4) (n i : ℕ) :
    hasseZ5 i (Polynomial.monomial n a) = Polynomial.monomial n (hasseZ4 i a) := by
  apply Polynomial.ext
  intro k
  rw [coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]; split <;> simp

lemma pack_z (i : ℕ) (H : Poly5) : pderiv 3 (pack BaseField (hasseZ5 i H)) =
    (i+1) • pack BaseField (hasseZ5 (i+1) H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg => rw [hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add]; simp only [nsmul_eq_mul,mul_add]
  | monomial n a =>
    rw [slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
      ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pderiv_pow,pderiv_X_of_ne (by decide : (4:Fin 5) ≠ 3)]
    have h := pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
    change pderiv 3 (rename Fin.castSucc (hasseZ4 i a)) = _ at h
    rw [h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring

lemma pack_z_iter (i : ℕ) (H : Poly5) : (pderiv 3)^[i] (pack BaseField H) =
    i.factorial • pack BaseField (hasseZ5 i H) := by
  induction i with
  | zero =>
    have h : hasseZ5 0 H = H := by ext j; rw [coeff_hasseZ5,hasseZ4_zero]
    simp [h]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]

lemma pack_v_iter (j : ℕ) (H : Poly5) : (pderiv 4)^[j] (pack BaseField H) =
    j.factorial • pack BaseField (Polynomial.hasseDeriv j H) := by
  have h : (pderiv 4)^[j] (pack BaseField H) = pack BaseField ((Polynomial.derivative)^[j] H) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
  rw [h,←Polynomial.factorial_smul_hasseDeriv]
  change pack BaseField (j.factorial • Polynomial.hasseDeriv j H) = _
  rw [map_nsmul]

lemma mix_pack (i j : ℕ) (H : Poly5) :
    mix i j (pack BaseField H) =
      i.factorial • j.factorial • pack BaseField (Polynomial.hasseDeriv j (hasseZ5 i H)) := by
  unfold mix
  rw [(commute5 3 4).iterate_iterate i j _,pack_z_iter]
  have hh : Function.Commute (pderiv 4 : Jets5 → Jets5) (fun x => i.factorial • x) :=
    fun a => map_nsmul (pderiv 4) _ _
  rw [hh.iterate_left j _,pack_v_iter]



lemma iter_small (i : Fin 5) (k : ℕ) (f : Jets5) :
    ((pderiv i)^[k] f).totalDegree ≤ f.totalDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (dsmall _ _).trans ih

theorem Branch.discover (br : Branch p q W) (hf : FreeYZ S) (hs : S.IsPrime) (hd : d4 S = 2)
    (hle : W ≤ sheet S) (hF : Size F ((d,t,u,w),a) b) (hne : F ≠ 0)
    (hn : p.totalDegree * q.totalDegree * (d+a+b) < p7000) (hlt : d+a+b < p7000)
    (hm : u ≤ m) (hg : u ≤ g) (hw : w ≤ m+g) :
    ∃ i ≤ m, ∃ j ≤ g, specFrob (Polynomial.hasseDeriv j (hasseZ5 i F)) ∉ S := by
  by_contra! h
  refine br.escape hf hle ((box_total hF).trans_lt hlt)
    (fun he => hne ((map_eq_zero_iff (pack BaseField) (pack BaseField).injective).mp he))
    (box_band hF hm hg) hw ?_
  intro i hi j hj
  apply br.rise hs hd hf hle
  · have ht : (mix i j (pack BaseField F)).totalDegree ≤ d+a+b :=
      (iter_small _ _ _).trans ((iter_small _ _ _).trans (box_total hF))
    exact (Nat.mul_le_mul_left _ ht).trans_lt hn
  · rw [mix_pack,nsmul_eq_mul,nsmul_eq_mul]
    exact (sheet S).mul_mem_left _ ((sheet S).mul_mem_left _ (sheet_mem.mpr (h i hi j hj)))


end
end Koala7049.Lift
