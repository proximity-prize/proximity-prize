import ProximityPrize.SubmissionLower.LiftGraph7049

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

local instance ringLiftConj7049 : CommRing Poly5 := inferInstance

open Koala7000.FloorBeforeFrob (specFrob swapZVConj coeff_swapZVConj swapZVConj_hasCap4
  aeval_jetPoint_specFrob_swapZVConj σB poly4EquivPolyZ emb34 specFrob_hasCap4
  hasseZ5 hasseZ4)
open K1 (K)
variable {p : Poly4} {S : Ideal Poly4} {d t u w a b m g : ℕ}

abbrev dual (p : Poly4) := pack BaseField (swapZVConj p)
abbrev imageP (p : Poly4) := specFrob (swapZVConj p)
def jump : Fin 4 → Fin 5 := ![0,1,2,4]

lemma dual_eq (p : Poly4) : dual p = rename jump (MvPolynomial.map (σB : BaseField →+* BaseField) p) := by
  let lhs := (pack BaseField).toAlgHom.toRingHom.comp swapZVConj
  let rhs := (rename jump).toRingHom.comp (MvPolynomial.map (σB : BaseField →+* BaseField) (σ:=Fin 4))
  change lhs p = rhs p
  have he : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · ext c
      simp [lhs,rhs,swapZVConj,poly4EquivPolyZ,emb34,pack_C]
    · intro i
      fin_cases i <;> simp [lhs,rhs,swapZVConj,poly4EquivPolyZ,emb34,pack_C,pack_X,jump] <;> rfl
  rw [he]

lemma meet_dual (p : Poly4) : pderiv 3 (dual p) = 0 := by
  rw [dual_eq]
  generalize MvPolynomial.map (σB : BaseField →+* BaseField) p = f
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    have h : jump i ≠ 3 := by fin_cases i <;> decide
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne h]
    simp

lemma deriv_dual (i : Fin 4) (p : Poly4) :
    pderiv (jump i) (dual p) = dual (pderiv i p) := by
  rw [dual_eq,dual_eq,pderiv_rename (show Function.Injective jump by decide),pderiv_map]

lemma deriv_base (i : Fin 4) (p : Poly4) :
    pderiv i.castSucc (base p) = base (pderiv i p) := by
  rw [base,base,pack_C,pack_C,pderiv_rename (Fin.castSucc_injective 4)]

lemma image_eval {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) (p : Poly4) :
    imageP p ∈ pointKer4 (jetPoint M F γ) ↔ p ∈ pointKer4 (jetPoint M F γ) := by
  change eval (jetPoint M F γ) (imageP p) = 0 ↔ eval (jetPoint M F γ) p = 0
  rw [← MvPolynomial.aeval_eq_eval,
    imageP,aeval_jetPoint_specFrob_swapZVConj M F hγ,map_eq_zero_iff _ σB.injective]

lemma dual_ne (hp : p ≠ 0) : swapZVConj p ≠ 0 := by
  intro h
  have he : dual p = 0 := by rw [dual,h,map_zero]
  rw [dual_eq] at he
  have hi := MvPolynomial.rename_injective (R:=BaseField) jump (show Function.Injective jump by decide)
  have hj := MvPolynomial.map_injective (σ := Fin 4) (σB : BaseField →+* BaseField) σB.injective
  exact hp (hj (hi (by rw [he,map_zero,map_zero])))

lemma dual_size (hc : HasCap4 p ((d,t,u,w),a)) : Size (swapZVConj p) ((d,t,u,w),0) a :=
  ⟨(swapZVConj_hasCap4 hc).1,(swapZVConj_hasCap4 hc).2⟩

lemma dual_degree (hc : HasCap4 p ((d,t,u,w),a)) : (dual p).totalDegree ≤ d+a := by
  simpa only [Nat.add_zero] using box_total (dual_size hc)

lemma image_cap (hc : HasCap4 p ((d,t,u,w),a)) : HasCap4 (imageP p) ((d,t,u,w),a*p7000) := by
  simpa only [Nat.zero_add] using specFrob_hasCap4 (dual_size hc).deg (dual_size hc).cap

lemma proper_image (hp : Irreducible p) (hc : HasCap4 p ((d,t,u,w),a))
    (he : 0 < p.degreeOf 2) (hz : 0 < p.degreeOf 3) (hs : (d+a)*(d+a) < p7000) :
    ¬ p ∣ imageP p := by
  intro h
  exact base_avoids hz (dual_ne hp.ne_zero) (dual_size hc)
    (lift_hypersurface hp he ((Nat.mul_le_mul (base_bound hc) (dual_degree hc)).trans_lt hs) h)



open Koala7000.StaticDiff (natDegree_affineHilbertPolynomial_ext5_eq dimLE4_iff_hilbert_le)

lemma clean_branch {h A : ℕ} {u0 del} (M : P1.ModelAt h u0 del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) (hp : Irreducible p)
    (hc : HasCap4 p ((d,t,u,w),a)) (hz : 0 < p.degreeOf 3) (hn : (d+a)*(d+a) < p7000)
    (hs : S.IsPrime) (hps : p ∈ S) (hqs : imageP p ∈ S) (hle : S ≤ pointKer4 (jetPoint M F γ))
    (he : pderiv 2 p ∉ pointKer4 (jetPoint M F γ)) (h3 : pderiv 3 p ∉ pointKer4 (jetPoint M F γ)) :
    ∃ W ≤ sheet S, Branch (base p) (dual p) W := by
  have hout (i : Fin 4) (h : pderiv i p ∉ pointKer4 (jetPoint M F γ)) :
      pderiv i.castSucc (base p) ∉ sheet S ∧ pderiv (jump i) (dual p) ∉ sheet S := by
    rw [deriv_base,deriv_dual,base_mem,dual,sheet_mem]
    exact ⟨fun h' => h (hle h'),fun h' => h ((image_eval M F hγ _).mp (hle h'))⟩
  obtain ⟨h2,h2'⟩ := hout 2 he
  obtain ⟨hz',hv⟩ := hout 3 h3
  exact choose_branch hs (base_prime hp) (base_avoids hz (dual_ne hp.ne_zero) (dual_size hc))
    (base_mem.mpr hps) (sheet_mem.mpr hqs)
    ((Nat.mul_le_mul (base_bound hc) (dual_degree hc)).trans_lt hn)
    (by rw [base,pack_C,pd_last]) (meet_dual _) hz' hv h2 h2'

lemma shape_dim (hs : S.IsPrime) (h : DimLE4 S 2 ∧ ¬ DimLE4 S 1) : d4 S = 2 := by
  have hu := (dimLE4_iff_hilbert_le hs.ne_top 2).mp h.1
  have hn := mt (dimLE4_iff_hilbert_le hs.ne_top 1).mpr h.2
  rw [natDegree_affineHilbertPolynomial_ext5_eq] at hu hn
  unfold d4
  omega

def Active (p : Poly4) (S : Ideal Poly4) : Prop :=
  FreeYZ S ∧ ∃ W ≤ sheet S, Branch (base p) (dual p) W

lemma Active.escape (ha : Active p S) (hs : S.IsPrime) (hd : DimLE4 S 2 ∧ ¬ DimLE4 S 1)
    (hc : HasCap4 p ((d,t,u,w),a)) {H : Poly5} {D T U V A B : ℕ}
    (hf : Size H ((D,T,U,V),A) B) (hne : H ≠ 0)
    (hn : (d+a)*(d+a)*(D+A+B) < p7000) (hlt : D+A+B < p7000)
    (hm : U ≤ m) (hg : U ≤ g) (hw : V ≤ m+g) :
    ∃ i ≤ m, ∃ j ≤ g, specFrob (Polynomial.hasseDeriv j (hasseZ5 i H)) ∉ S := by
  obtain ⟨hfree,W,hwS,br⟩ := ha
  exact br.discover hfree hs (shape_dim hs hd) hwS hf hne
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (base_bound hc) (dual_degree hc))).trans_lt hn)
    hlt hm hg hw


end
end Koala7049.Lift
