import ProximityPrize.SubmissionLower.BookSpringPrice7059
import ProximityPrize.SubmissionLower.BookSpringVanishing7059
import ProximityPrize.SubmissionLower.LiftOrder7049
import ProximityPrize.SubmissionLower.BookRectMetricRouteLattice7054

set_option autoImplicit false
set_option Elab.async false

section SpringForeign7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}


local instance : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP K1_14.L p7000 := charP_of_injective_algebraMap (algebraMap K K1_14.L).injective p7000
    have hLP : CharP (Polynomial K1_14.L) p7000 := inferInstance
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial K1_14.L) BaseField) p7000
lemma keep {P : Cap4} {a : ℕ} : ∀ (i : Fin 4) (f : Poly4), HasCap4 f (P, a) → HasCap4 (MvPolynomial.pderiv i f) (P, a) := by
    intro i f hf m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hsp : m + Finsupp.single i 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, zero_mul])
    have hcap := hf (m + Finsupp.single i 1) hsp
    simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply] at hcap ⊢
    fin_cases i <;> simp at hcap <;> omega
  -- Helper: `degreeOf i f < p7000` and `0 < degreeOf i f` implies `pderiv i f ≠ 0` and strictly smaller `totalDegree`.
lemma d_ne : ∀ (i : Fin 4) (f : Poly4),
      0 < f.degreeOf i → f.degreeOf i < p7000 →
      MvPolynomial.pderiv i f ≠ 0 ∧ (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
    intro i f hpos hlt
    have hne : f ≠ 0 := by intro h0; simp [h0] at hpos
    have hdeg_ex : ∃ m ∈ f.support, m i = f.degreeOf i := by
      have hne_s : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m i)
      refine ⟨m, hm, ?_⟩
      rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]
      exact hmax.symm
    obtain ⟨m, hm, hmi⟩ := hdeg_ex
    have hpne : MvPolynomial.pderiv i f ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : Poly4 => g.coeff (m - Finsupp.single i 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv] at hc
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [hadd] at hc
      have hmi_ne : ((m i : ℕ) : BaseField) ≠ 0 := by
        intro h0
        rw [CharP.cast_eq_zero_iff BaseField p7000] at h0
        have hle := Nat.le_of_dvd (by omega) h0
        omega
      have hf_ne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmi_pos : 1 ≤ m i := by rw [hmi]; exact hpos
      have hcoeff_eq : (((m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i : ℕ) : BaseField) + 1 = (m i : BaseField) := by
        have hnat : (m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i + 1 = m i := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [← hnat, Nat.cast_add, Nat.cast_one]
      rw [hcoeff_eq] at hc
      exact mul_ne_zero hf_ne hmi_ne hc
    have htd : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
      have hne_sp : (MvPolynomial.pderiv i f).support.Nonempty := MvPolynomial.support_nonempty.mpr hpne
      rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hne_sp, Finset.sup'_lt_iff]
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      have hsp : s + Finsupp.single i 1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr fun h0 => hs (by rw [h0, zero_mul])
      have hle := MvPolynomial.le_totalDegree hsp
      have hsum_add : (s + Finsupp.single i 1).sum (fun _ k => k) = s.sum (fun _ k => k) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact ⟨hpne, htd⟩

lemma spatial (i : Fin 3) (hf : HasCap4 q (c,a)) :
    q.degreeOf i.castSucc ≤ c.1 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  have hcap := hf m hm
  simp only [Support4Cap, Set.mem_ofPred_eq] at hcap
  fin_cases i <;> dsimp <;> omega

lemma move_derivative (q : Poly4) :
    pderiv 2 (toPoly3Z q) = toPoly3Z (pderiv 2 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly3Z]
  | add q t hq ht => rw [map_add,map_add,map_add,map_add,hq,ht]
  | mul_X q i hq =>
    rw [map_mul,pderiv_mul,pderiv_mul,hq,map_add,map_mul,map_mul]
    fin_cases i <;> simp [toPoly3Z,pderiv_X]

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringForeign7059

section SpringTangent7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



def push (q : Poly4) : Poly4 :=
  pderivX q + MvPolynomial.X 1 * pderiv 0 q + 2 * (MvPolynomial.X 2 * pderiv 1 q)

lemma push_along (hq : MvPolynomial.eval (jetPoint M F γ) q = 0) (he : pderiv 2 q = 0) :
    MvPolynomial.eval (jetPoint M F γ) (push q) = 0 := by
  let w := jetPoint M F γ
  have ht := dX_eval w q
  have h₀ : dX (w 0) = w 1 := dX_polyJetPoint_0 (K1_14.liftPoly (F.scalar γ))
  have h₁ : dX (w 1) = 2 * w 2 := dX_polyJetPoint_1 (K1_14.liftPoly (F.scalar γ))
  have h₃ : dX (w 3) = 0 := dX_C _
  change MvPolynomial.eval w q = 0 at hq
  rw [hq,dX_zero,Fin.sum_univ_four,h₀,h₁,h₃,he,map_zero] at ht
  change MvPolynomial.eval w (push q) = 0
  rw [push,map_add,map_add,map_mul,MvPolynomial.eval_X,map_mul,map_ofNat,map_mul,MvPolynomial.eval_X,ht]
  ring

lemma swap_d (q : Poly4) : pderiv 2 (pderivX q) = pderivX (pderiv 2 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [pderivX_C,pderivX_zero]
  | add p q h k => rw [pderivX_add,map_add,map_add,pderivX_add,h,k]
  | mul_X p i h =>
    rw [pderivX_mul,pderiv_mul,pderivX_X,mul_zero,add_zero,pderiv_mul,h,pderivX_add,
        pderivX_mul,pderivX_mul,pderivX_X]
    by_cases hi : (2:Fin 4) = i
    · have hd : pderivX 1 = 0 := by rw [←MvPolynomial.C_1,pderivX_C,dX_one,map_zero]
      subst i
      simp [pderiv_X,hd]
    simp [pderiv_X,hi,pderivX_zero]

lemma push_e (he : pderiv 2 q = 0) : pderiv 2 (push q) = 2 * pderiv 1 q := by
  rw [push,map_add,map_add,swap_d,he,pderivX_zero]
  rw [pderiv_mul,pderiv_mul,pderiv_mul,pderiv_comm 2 0 q,pderiv_comm 2 1 q,he]
  have h2 : (pderiv 2) (2:Poly4) = 0 := by rw [←one_add_one_eq_two,map_add];simp
  simp [pderiv_X,h2]

lemma within (c : Cap4) (d w : ℕ) (hc : leCap4 c (Slim.box d w)) :
    leCap4 c (Slim.box (d+1) (w+2)) := by
  simp only [leCap4,Slim.box] at *
  omega

lemma push_cap (hq : HasCap4 q (Slim.box d w,a)) :
    HasCap4 (push q) (Slim.box (d+1) (w+2),a) := by
  apply hasCap4_add
  · apply hasCap4_add
    · exact hasCap4_mono (c1:=(Slim.box d w,a)) ⟨within _ d w ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,le_rfl⟩ (hasCap4_pderivX hq)
    · refine hasCap4_mono ?_ (hasCap4_mul hasCap4_X_1 (keep 0 q hq))
      simp only [leClass4,leCap4,addClass4,addCap4,Slim.box,ray2]
      omega
  · rw [←one_add_one_eq_two,add_mul,one_mul]
    have hx : HasCap4 (MvPolynomial.X 2 * pderiv 1 q) (Slim.box (d+1) (w+2),a) := by
      refine hasCap4_mono ?_ (hasCap4_mul hasCap4_X_2 (keep 1 q hq))
      simp only [leClass4,leCap4,addClass4,addCap4,Slim.box,J0Class4]
      omega
    exact hasCap4_add hx hx

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringTangent7059

section SpringContact7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



lemma proper (h : Several C) (hc : Chamber4 c) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ)) (hf : HasCap4 q (c,a))
    (hl : curveDeg4 C (c,a) < (Δ.card:ℚ))
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) q = 0) : q ∈ C := by
  by_contra hn
  exact hl.not_ge (curve_proper_cut_count M F h.hp h.dim hc hf hn (jetPoint M F)
    (jetPoint_injOn M F) hs ho hz)

lemma least (hc : c.1 < p7000)
    (hex : ∃ q : Poly4, HasCap4 q (c,a) ∧ q ≠ 0 ∧ q ∈ C) :
    ∃ q : Poly4, HasCap4 q (c,a) ∧ q ≠ 0 ∧ q ∈ C ∧
      ∀ i : Fin 3, pderiv i.castSucc q ∈ C → q.degreeOf i.castSucc = 0 := by
  let p : ℕ → Prop := fun d => ∃ q : Poly4,
    HasCap4 q (c,a) ∧ q ≠ 0 ∧ q ∈ C ∧ q.totalDegree = d
  have hh : ∃ d, p d := by
    obtain ⟨q,hq,hn,h⟩ := hex
    exact ⟨q.totalDegree,q,hq,hn,h,rfl⟩
  obtain ⟨q,hq,hn,h,e⟩ := Nat.find_spec hh
  refine ⟨q,hq,hn,h,?_⟩
  intro i hi
  by_contra! hpos
  obtain ⟨hne,hl⟩ := d_ne i.castSucc q (Nat.pos_of_ne_zero hpos) ((spatial i hq).trans_lt hc)
  rw [e] at hl
  exact Nat.find_min hh hl ⟨_,keep _ _ hq,hne,hi,rfl⟩

lemma lift_plane (hc : HasCap4 q (Slim.box d w,a)) (h1 : q.degreeOf 1 = 0)
    (h2 : q.degreeOf 2 = 0) :
    toPoly3Z q ∈ room (Slim.box d 0) := by
  have hx : HasCap4 q (Slim.box d 0,a) := by
    intro m hm
    have h1' := (MvPolynomial.monomial_le_degreeOf 1 hm).trans h1.le
    have h2' := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h2.le
    have hh := hc _ hm
    simp only [Support4Cap,Slim.box,Set.mem_setOf_eq] at hh ⊢
    omega
  exact room_iff.mpr (toPoly3Z_support_subset hx)

lemma gradient (h : Several C) (hd : Chamber4 (Slim.box (d+1) (w+2))) (hc : d < p7000)
    (hs : Δ ⊆ Γ) (ho : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ))
    (ha : Koala7059.Spring.alone (C.map toPoly3Z) d)
    (hex : ∃ q : Poly4, HasCap4 q (Slim.box d w,a) ∧ q ≠ 0 ∧ q ∈ C)
    (hl : curveDeg4 C (Slim.box (d+1) (w+2),a) < (Δ.card:ℚ)) :
    ∃ g ∈ Slim.rows (Slim.box (d+1) (w+2)) (C.map toPoly3Z), pderiv 2 g ∉ C.map toPoly3Z := by
  obtain ⟨q,hq,hn,h',hmin⟩ := least hc hex
  have convert (f : Poly4) (hf : HasCap4 f (Slim.box (d+1) (w+2),a))
      (he : f ∈ C) (hd : pderiv 2 f ∉ C) :
      toPoly3Z f ∈ Slim.rows (Slim.box (d+1) (w+2)) (C.map toPoly3Z) ∧
      pderiv 2 (toPoly3Z f) ∉ C.map toPoly3Z := by
    refine ⟨⟨room_iff.mpr (toPoly3Z_support_subset hf),Ideal.mem_map_of_mem _ he⟩,?_⟩
    rwa [move_derivative,mem_map_toPoly3Z_iff h.hp h.dz]
  by_cases h2 : pderiv 2 q ∈ C
  · have h2' : q.degreeOf 2 = 0 := hmin 2 h2
    have h1 : pderiv 1 q ∉ C := by
      intro h1
      have h0 : q.degreeOf 1 = 0 := hmin 1 h1
      have hx := ha _ (lift_plane hq h0 h2') (Ideal.mem_map_of_mem _ h')
      exact hn (toPoly3Z_injective (hx.trans (map_zero _).symm))
    have he : pderiv 2 q = 0 := pderiv_eq_zero_of_degreeOf_eq_zero h2'
    refine ⟨_,convert (push q) (push_cap hq) ?_ ?_⟩
    · exact proper h hd hs ho (push_cap hq) hl
        (fun γ hγ => push_along (RingHom.mem_ker.mp (ho _ hγ h')) he)
    · rw [push_e he]
      have := h.hp
      have hn' : (2:Poly4) ∉ C := by
        simpa using (Koala7049.Lift.small_cast4 C (n:=2) (by decide) (by decide))
      exact h.hp.mul_notMem hn' h1
  exact ⟨_,convert q (hasCap4_mono (c1:=(Slim.box d w,a))
    ⟨within _ d w ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,le_rfl⟩ hq) h' h2⟩

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringContact7059

section SpringIndependent7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



lemma shift (h : Several C) (hv : Valid D M κ L) (he : FiniteAt C)
    (hu : curveDeg4 C UClass4 ≤ (n:ℚ)) (hw : w+1 ≤ d) (hhi : d < p7000)
    (hL : leCap4 (Slim.box (d+1) (w+2)) L)
    (hs : 2*n ≤ Slim.count (Slim.box d w))
    (hprice : ¬ PricedCurve M L C) :
    ∃ g ∈ Slim.rows (Slim.box (d+1) (w+2)) (C.map toPoly3Z), pderiv 2 g ∉ C.map toPoly3Z := by
  have h₀ : 1 ≤ d := by omega
  have hx : Koala7059.Spring.alone (C.map toPoly3Z) d := by
    intro f hf hj
    by_contra hn
    exact hprice (h.short hv h₀ hhi (le_trans (Nat.le_succ _) hL.1) hf hn hj)
  have hd := chamber_box (show w ≤ d by omega)
  have hd' := chamber_box (show w+2 ≤ d+1 by omega)
  by_contra hh
  apply hprice
  refine ⟨h.hp,hv.ch,?_⟩
  intro _ _ Γ F Δ hsub hon
  by_contra! hl
  have hall (γ) (hγ : γ ∈ Δ) : C ≤ pointKer4 (jetPoint M F γ) := by
    intro f hf
    exact RingHom.mem_ker.mpr (by simpa only [aeval_eq_eval] using hon γ hγ f hf)
  have hL' : leCap4 (Slim.box d w) L := by
    simp only [leCap4,Slim.box] at hL ⊢
    omega
  obtain ⟨a,ha,hb,hc⟩ := abundant h hv he hu hd hd' hL' hL hs hl
  exact hh (gradient h hd' hhi hsub hall hx (through_curve hd h hsub hall ha hb) hc)

lemma no_E (h : idx g ≤ 1) : pderiv 2 g = 0 := by
  apply pderiv_eq_zero_of_degreeOf_eq_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  have := idx_le.mp h m hm
  omega

lemma outside (hg : g ∈ P) (ht : idx g ≤ 1) {q : Poly3Z} (hq : pderiv 2 q ∉ P) :
    ¬g ∣ q := by
  rintro ⟨r,rfl⟩
  apply hq
  rw [pderiv_mul,no_E ht,zero_mul,zero_add]
  exact Ideal.mul_mem_right _ _ hg

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringIndependent7059

section SpringMarket7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



variable {N J R T S U B : ℕ}

def Next (N J : ℕ) (P : Ideal Poly3Z) (g : Poly3Z) :=
  ∃ i j d w : ℕ, j ≤ i ∧ w ≤ d ∧ i+d ≤ N ∧ j+w ≤ J ∧ g ∈ room (Slim.box i j) ∧
    ∃ f ∈ Slim.rows (Slim.box d w) P, ¬ g ∣ f

lemma Next.finish (h : Next N J P g) (hp : P.IsPrime)
    (hg : Prime g) (hgp : g ∈ P) (hc : Chamber4 c) (ho : Cover c P)
    (hl : leCap4 (addCap4 (Slim.box N J) c) (addCap4 L (3,2,1,3))) : isolatedWith P L := by
  obtain ⟨i,j,d,w,h1,h2,h3,h4,hg',f,hf,hf'⟩ := h
  obtain ⟨q,hq,hend⟩ := (pair_bound hg hf').step ho
  refine Slim.combine (chamber_box h1) (chamber_box h2) hc ?_
    ⟨g,hg',f,hf.1,q,hq.1,Slim.finish hgp hf.2 hq.2 hp hend⟩
  simp only [leCap4,addCap4,Slim.box] at hl ⊢
  omega

def Good (N J n lo t hi u : ℕ) :=
  ∀ {P : Ideal Poly3Z} [Module.Finite RatZ (Poly3Z ⧸ P)], Module.finrank RatZ (Poly3Z ⧸ P) ≤ n →
  ∀ {g : Poly3Z}, g ≠ 0 → lo ≤ g.totalDegree → t ≤ idx g →
    g.totalDegree ≤ hi → idx g ≤ u → Next N J P g

lemma ticket [Module.Finite RatZ (Poly3Z ⧸ P)] (hn : Module.finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hg : g ≠ 0) (h1 : j ≤ i) (h2 : w ≤ d) (h3 : i+d ≤ N) (h4 : j+w ≤ J)
    (h5 : t ≤ b) (h6 : n + Slim.count (Slim.box b t) < Slim.count (Slim.box d w))
    (h7 : g.totalDegree ≤ i) (h8 : idx g ≤ j)
    (h9 : d ≤ b + g.totalDegree) (h10 : w ≤ t + idx g) :
    Next N J P g := by
  refine ⟨i,j,d,w,h1,h2,h3,h4,mem_box.mpr ⟨h7,h8⟩,?_⟩
  refine Slim.second (chamber_box h2) (chamber_box h5)
    ((Nat.add_le_add_right hn _).trans_lt h6) ?_
  intro f hf
  by_cases h : f = 0
  · rw [h];exact Submodule.zero_mem _
  have hm := product_box hg h hf
  rw [mem_box]
  omega

lemma prev (he : FiniteAt C) (hf : Several C) (hv : Valid D M κ L)
    (hu : curveDeg4 C UClass4 ≤ (n:ℚ)) (hw : w+1 ≤ d) (hhi : d < p7000)
    (hL : leCap4 (Slim.box (d+1) (w+2)) L)
    (hs : 2*n ≤ Slim.count (Slim.box d w))
    (hprice : ¬ PricedCurve M L C) (hi : 1 ≤ i)
    (hg : g ∈ C.map toPoly3Z) (ht : idx g ≤ 1) (hd : g.totalDegree ≤ i)
    (hN : i+(d+1) ≤ N) (hJ : 1+(w+2) ≤ J) :
    Next N J (C.map toPoly3Z) g := by
  obtain ⟨z,hz,hp⟩ := shift hf hv he hu hw hhi hL hs hprice
  exact ⟨i,1,d+1,w+2,hi,by omega,hN,hJ,mem_box.mpr ⟨hd,ht⟩,z,hz,outside hg ht hp⟩

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringMarket7059

section SpringQuote7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



variable {N J B : ℕ}

structure Offer (N J n i j a : ℕ) : Prop where
  pos : 1 ≤ a
  hi : a ≤ i
  first : j ≤ i
  small : i ≤ N
  room : 3 ≤ J
  enough : J+a ≤ N
  full : n < Slim.count (Slim.box i j)
  rich : 2*n ≤ Slim.count (Slim.box (N-a-1) (J-3))
  left : Good N J n (a+1) 1 i 1
  right : Good N J n 1 2 i j

lemma Offer.take (h : Offer N J n i j a) (hN : N < p7000) (hL : leCap4 (Slim.box N J) L)
    (hf : Several C) (hv : Valid D M κ L) (he : FiniteAt C)
    (hu : curveDeg4 C UClass4 ≤ (n:ℚ)) (hprice : ¬ PricedCurve M L C) :
    ∃ g, Prime g ∧ g ∈ C.map toPoly3Z ∧ Next N J (C.map toPoly3Z) g := by
  have hn := Nat.cast_le.mp (he.price.trans hu)
  have := he.finite
  obtain ⟨v,hv',hv0⟩ := first_row (P:=C.map toPoly3Z) (chamber_box h.first) (hn.trans_lt h.full)
  obtain ⟨f,hf',hfp,hfv⟩ := Slim.prime_part he.prime hv'.2 hv0
  obtain ⟨h1,h2⟩ := mem_box.mp (box_dvd hv'.1 hv0 hfv)
  have h3 : 1 ≤ f.totalDegree := by
    by_contra! ht
    have hx := totalDegree_eq_zero_iff_eq_C.mp (show f.totalDegree = 0 by omega)
    have hy : f.coeff 0 ≠ 0 := fun hz => hf'.ne_zero (by rw [hx,hz,map_zero])
    exact hf'.not_isUnit (hx ▸ (isUnit_iff_ne_zero.mpr hy).map MvPolynomial.C)
  have h4 : 1 ≤ idx f := by
    by_contra! ht
    exact hprice (hf.short hv (h3.trans h1) (h.small.trans_lt hN) (h.small.trans hL.1)
      (mem_box.mpr ⟨h1,show idx f ≤ 0 by omega⟩) hf'.ne_zero hfp)
  refine ⟨f,hf',hfp,?_⟩
  by_cases hi : 2 ≤ idx f
  · exact h.right hn hf'.ne_zero h3 hi h1 h2
  by_cases ha : a < f.totalDegree
  · exact h.left hn hf'.ne_zero ha h4 h1 (by omega)
  have := h.enough
  have := h.room
  refine prev he hf hv hu (w:=J-3) (d:=N-a-1) (by omega) (by omega) ?_
    h.rich hprice h.pos hfp (by omega) (by omega) (by omega) (by omega)
  simp only [leCap4,Slim.box] at hL ⊢
  omega

lemma Offer.fit (h : Offer N J n i j a) (hN : N < p7000) (hL : leCap4 (Slim.box N J) L)
    (hc : Chamber4 c) (hl : leCap4 (addCap4 (Slim.box N J) c) (addCap4 L (3,2,1,3))) :
    StrongFit c L n := by
  constructor
  intro u del M κ D C hf hv he hu ho
  by_cases hp : PricedCurve M L C
  · exact ⟨C,L,rfl,hp,hv.cap,hv.price⟩
  obtain ⟨g,hg,hgc,hh⟩ := h.take hN hL hf hv he hu hp
  exact hf.offer hv he (hh.finish he.prime hg hgc hc ho hl)

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringQuote7059

section SpringShop7059

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



open Route (points twice_count)
variable {N J R S U B : ℕ}

def Closed (N J n l t h u : ℕ) : Bool :=
  let i := max h u
  let d := N-i
  let w := J-u
  let v := w-t
  let b := max (d-l) v
  decide (i ≤ N) && decide (u ≤ J) && decide (w ≤ d) &&
    decide (2*n + points b v < points d w)

lemma Closed.sound (hc : Closed N J n l t k j) : Good N J n l t k j := by
  let i := max k j
  let d := N-i
  let w := J-j
  let v := w-t
  let b := max (d-l) v
  have hv : v ≤ b := le_max_right ..
  simp only [Closed,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he : ((i ≤ N ∧ j ≤ J) ∧ w ≤ d) ∧ 2*n + points b v < points d w := hc
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
  rw [←twice_count hv,←twice_count h₃] at h₄
  intro P _ hn g hg hl ht hk hj
  exact ticket (i:=i) (j:=j) hn hg (le_max_right ..) h₃ (by omega) (by omega) hv
    (by omega) (hk.trans (le_max_left ..)) hj (by omega) (by omega)

def check (N J n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,l,t,h,u => Closed N J n l t h u
  | r+1,l,t,h,u =>
    if Closed N J n l t h u then true else
    if t < u ∧ (l = h ∨ 1 < u-t ∨ h-l < 7) then
      let s := t+(u-t)/2
      check N J n r l t h s && check N J n r l (s+1) h u
    else
      let s := l+(h-l)/2
      check N J n r l t s u && check N J n r (s+1) t h u

lemma check_sound (r : ℕ) (hc : check N J n r l t k j) : Good N J n l t k j := by
  induction r generalizing l t k j with
  | zero => exact Closed.sound hc
  | succ r ih =>
    rw [check] at hc
    split at hc
    · exact Closed.sound (by assumption)
    split at hc
    · simp only [Bool.and_eq_true] at hc
      intro P _ hn g hg hl ht hk hj
      rcases le_or_gt (idx g) (t+(j-t)/2) with hh|hh
      · exact ih hc.1 hn hg hl ht hk hh
      · exact ih hc.2 hn hg hl hh hk hj
    · simp only [Bool.and_eq_true] at hc
      intro P _ hn g hg hl ht hk hj
      rcases le_or_gt g.totalDegree (l+(k-l)/2) with hh|hh
      · exact ih hc.1 hn hg hl ht hh hj
      · exact ih hc.2 hn hg hh ht hk hj

def purchase (N J n i j a : ℕ) : Bool :=
  (decide (1 ≤ a) && decide (a ≤ i) && decide (j ≤ i) && decide (i ≤ N)) &&
  (decide (3 ≤ J) && decide (J+a ≤ N)) &&
  (decide (2*n < points i j) && decide (4*n ≤ points (N-a-1) (J-3))) &&
  (check N J n 25 (a+1) 1 i 1 && check N J n 25 1 2 i j)

theorem priced (N J n i j a : ℕ) (h : purchase N J n i j a) : Offer N J n i j a := by
  simp only [purchase,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a1,a2⟩,ji⟩,ir⟩,⟨t₁,t₂⟩⟩,⟨f₁,f₂⟩⟩,h1,h2⟩ := h
  rw [←twice_count ji] at f₁
  rw [←twice_count (show J-3 ≤ N-a-1 by omega)] at f₂
  exact ⟨a1,a2,ji,ir,t₁,t₂,by omega,by omega,check_sound _ h1,check_sound _ h2⟩

end Motion

end Ladder
end Rect

end
end Koala7054

end SpringShop7059
