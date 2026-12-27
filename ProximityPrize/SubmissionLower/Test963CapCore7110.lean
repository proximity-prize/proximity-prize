import ProximityPrize.SubmissionLower.Test963Slateord9_20
import ProximityPrize.SubmissionLower.Test963Slateord6_3
import ProximityPrize.SubmissionLower.Test963Slateord9_16
import ProximityPrize.SubmissionLower.Test963Slateord9_19
import ProximityPrize.SubmissionLower.Test963Reduction7101
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Triple
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Aster71.Bevel
open scoped Classical Pointwise
local notation "pd" => MvPolynomial.pderiv
variable {k : Type} [Field k] [CharP k 2130706433] {H F : Form k} {n r : ℕ}

theorem pure_iter (hr : Raw.index F ≤ 0) (hd : F.totalDegree=n)
    (hu : n≤12) (hl : r≤n) :
    (iter 0 r F).coeff (Finsupp.single 0 (n-r)) ≠ 0 ∨ F=0 := by
  by_cases hz : F=0
  · exact Or.inr hz
  left
  obtain ⟨x,hx,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hz) (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  have hw : ord x ≤ Raw.index F := Finset.le_sup (f:=fun x : Shape => ord x) hx
  rw [ord_eq] at hw
  rw [deg_eq] at hx'
  have hs : x=Finsupp.single 0 n := by
    ext i
    fin_cases i <;> simp [Finsupp.single_apply] <;> omega
  apply nonzero_after 0 (by rw [Finsupp.single_eq_same];omega)
  rw [←Finsupp.single_add,Nat.sub_add_cancel hl,←hs]
  exact mem_support_iff.mp hx

theorem affine_iter (hr : Raw.index F ≤ 0) (hd : F.totalDegree=n+1) (hl : n≤10) :
    iter 0 n F≠0 ∧ topSlope (iter 0 n F)≤1 := by
  have hn : F≠0 := by intro he;rw [he,totalDegree_zero] at hd;omega
  have hc := (pure_iter hr hd (by omega) (Nat.le_succ n)).resolve_right hn
  have ht := (slope_range F).2
  have hh := iter_slope 0 n F
  rw [show Bevel.slope 0 = 1 by decide] at hh
  exact ⟨fun he => hc (by simp [he]),by omega⟩

private theorem dropSlope (i : Fin 4) (P : Form k) :
    topSlope (pd i P) ≤ topSlope P-Bevel.slope i :=
  weightedTotalDegree_pderiv_le_sub Bevel.slope i P

local notation "idx" => Finsupp.single (0 : Fin 4) 8
private theorem absent (h : topSlope F < 8) : F.coeff idx=0 := by
  by_contra he
  have h₁ : Finsupp.weight Bevel.slope idx ≤ topSlope F := Finset.le_sup
    (f:=fun x : Shape => Finsupp.weight Bevel.slope x) (mem_support_iff.mpr he)
  rw [Finsupp.weight_single,show Bevel.slope 0 = 1 by decide] at h₁
  simp at h₁
  omega
theorem crest_short (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hz : crest H=0) (hs : topSlope H≤13) (hb : H.totalDegree≤11) :
    (pd 3 (pd 3 H)).totalDegree ≤ 8 := by
  have hw : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : (pd 3 (pd 3 H)).totalDegree ≤ 9 := degree_step 3 (degree_step 3 hb)
  by_contra! hg
  have h := (pure_iter hw (by omega : (pd 3 (pd 3 H)).totalDegree=9)
    (by decide) (by decide : 1≤9)).resolve_right (twice_ne ht)
  have ha := absent (F:=pd 2 (pd 2 (pd 2 H))) (by
    have := dropSlope 2 H
    have := dropSlope 2 (pd 2 H)
    have := dropSlope 2 (pd 2 (pd 2 H))
    unfold Bevel.slope at *;norm_num at *;omega)
  have hb' := absent (F:=pd 1 (pd 2 (pd 3 H))) (by
    have := dropSlope 3 H
    have := dropSlope 2 (pd 3 H)
    have := dropSlope 1 (pd 2 (pd 3 H))
    unfold Bevel.slope at *;norm_num at *;omega)
  have he := congrArg (fun P : Form k => P.coeff idx) hz
  simp only [crest,coeff_neg,show (8:Form k)=MvPolynomial.C (8:Polynomial k) by rw [map_ofNat],show (72:Form k)=MvPolynomial.C (72:Polynomial k) by rw [map_ofNat],show (108:Form k)=MvPolynomial.C (108:Polynomial k) by rw [map_ofNat],MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,ha,hb',MvPolynomial.coeff_zero,Finsupp.zero_apply,mul_zero,zero_add,neg_eq_zero] at he
  have hpos : (108:Polynomial k)≠0 := by
    rw [←Nat.cast_ofNat]; exact mt (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 108).mp (by decide)
  exact (mul_ne_zero hpos h) he

theorem fourth_short (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hz : fourth H=0) (hs : topSlope H≤14) (hb : H.totalDegree≤12) :
    (pd 3 (pd 3 H)).totalDegree ≤ 9 := by
  have hw : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : (pd 3 (pd 3 H)).totalDegree ≤ 10 := degree_step 3 (degree_step 3 hb)
  by_contra! hg
  have h := (pure_iter hw (by omega : (pd 3 (pd 3 H)).totalDegree=10)
    (by decide) (by decide : 2≤10)).resolve_right (twice_ne ht)
  have ht' (i j l : Fin 4) (hi : i≠0) (hj : j≠0) (hl : l≠0) :
      topSlope (pd i (pd j (pd l H))) ≤ 8 := by
    have := dropSlope l H
    have := dropSlope j (pd l H)
    have := dropSlope i (pd j (pd l H))
    simp only [Bevel.slope,if_neg hi,if_neg hj,if_neg hl] at *
    omega
  have hh (i j l o : Fin 4) (hj : j≠0) (hl : l≠0) (ho : o≠0) :
      (pd i (pd j (pd l (pd o H)))).coeff idx=0 := by
    apply absent
    have := ht' j l o hj hl ho
    have := dropSlope i (pd j (pd l (pd o H)))
    unfold Bevel.slope at *
    split_ifs at * <;> omega
  have he := congrArg (fun P : Form k => P.coeff idx) hz
  have ha := hh 1 1 2 2 (by decide) (by decide) (by decide)
  have hb' := hh 0 2 2 2 (by decide) (by decide) (by decide)
  have hc := hh 1 1 1 3 (by decide) (by decide) (by decide)
  have hf := hh 0 1 2 3 (by decide) (by decide) (by decide)
  simp only [fourth,show (24:Form k)=MvPolynomial.C (24:Polynomial k) by rw [map_ofNat],show (32:Form k)=MvPolynomial.C (32:Polynomial k) by rw [map_ofNat],show (288:Form k)=MvPolynomial.C (288:Polynomial k) by rw [map_ofNat],show (216:Form k)=MvPolynomial.C (216:Polynomial k) by rw [map_ofNat],MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,ha,hb',hc,hf,MvPolynomial.coeff_zero,Finsupp.zero_apply,mul_zero,zero_add] at he
  have hpos : (216:Polynomial k)≠0 := by
    rw [←Nat.cast_ofNat]; exact mt (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 216).mp (by decide)
  exact (mul_ne_zero hpos h) he
end Aster71.Contact.Triple
end
