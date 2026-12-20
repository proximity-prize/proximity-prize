import ProximityPrize.SubmissionLower.LiftTower7049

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

local instance ringLiftPack7049 : CommRing Poly5 := inferInstance

open Koala7000.FloorBeforeFrob (specFrob hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
  hasseZ4_zero hasseZ5_add hasseZ5_smul hasseDeriv_hasseZ5_comm specFrob_hasCap4 hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
variable {p q : Jets5} {W : Ideal Jets5} {S : Ideal Poly4} {w m g d t u a b : ℕ} {F : Poly5}

lemma box5 (hf : Size F ((d,t,u,w),a) b) {r : Fin 5 →₀ ℕ}
    (hr : r ∈ (pack BaseField F).support) :
    r 0 + r 1 + r 2 ≤ d ∧ r 2 ≤ u ∧ r 1 + 2*r 2 ≤ w ∧ r 3 ≤ a ∧ r 4 ≤ b := by
  rw [F.as_sum_range_C_mul_X_pow,map_sum] at hr
  obtain ⟨i,hi,hr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
  rw [map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
  obtain ⟨s,hs,l,hl,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have he : l = Finsupp.single (4 : Fin 5) i := by
    simpa [MvPolynomial.support_monomial] using hl
  subst l
  have hd : i ≤ b := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.deg
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  have h := hf.cap i _ hk
  have hh : ∀ j : Fin 4, (emb45Exp k + Finsupp.single (4 : Fin 5) i) j.castSucc = k j := by
    intro j
    rw [Finsupp.add_apply,emb45Exp_apply_castSucc,Finsupp.single_eq_of_ne (show j.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
  have hj : (emb45Exp k + Finsupp.single (4 : Fin 5) i) 4 = i := by
    rw [Finsupp.add_apply,emb45Exp_apply_last,Finsupp.single_eq_same,zero_add]
  let x := emb45Exp k + Finsupp.single (4 : Fin 5) i
  change x (0:Fin 4).castSucc + x (1:Fin 4).castSucc + x (2:Fin 4).castSucc ≤ d ∧
    x (2:Fin 4).castSucc ≤ u ∧ x (1:Fin 4).castSucc + 2*x (2:Fin 4).castSucc ≤ w ∧
    x (3:Fin 4).castSucc ≤ a ∧ x 4 ≤ b
  dsimp only [x]
  simp only [hh,hj]
  exact ⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩

lemma box_total (hf : Size F ((d,t,u,w),a) b) : (pack BaseField F).totalDegree ≤ d+a+b := by
  apply Finset.sup_le
  intro r hr
  obtain ⟨hd,_,_,ha,hb⟩ := box5 hf hr
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_five]
  omega

lemma box_band (hf : Size F ((d,t,u,w),a) b) (hm : u ≤ m) (hg : u ≤ g) :
    Band (pack BaseField F) m g w := by
  intro r hr
  obtain ⟨_,hu,hw,_⟩ := box5 hf hr
  exact ⟨hu.trans hm,hu.trans hg,hw⟩

lemma box_slice {c : Class4} (hf : Size F c b) (i j : ℕ) :
    Size (Polynomial.hasseDeriv j (hasseZ5 i F)) c b := by
  apply Size.deriv
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_,fun k => ?_⟩
  · rw [coeff_hasseZ5,Polynomial.coeff_eq_zero_of_natDegree_lt (hf.deg.trans_lt hk),map_zero]
  · rw [coeff_hasseZ5]
    exact hasCap4_mono (by simp [leClass4,leCap4]) (hasCap4_hasseZ4 i (hf.cap k))

lemma pd_last (f : Poly4) : pderiv 4 (rename Fin.castSucc f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last i)]
    simp

lemma pack_v (F : Poly5) :
    pderiv 4 (pack BaseField F) = pack BaseField (Polynomial.derivative F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pd_last,pderiv_pow,pderiv_X_self]
    simp [pack_C,pack_X]


end
end Koala7049.Lift
