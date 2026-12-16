import ProximityPrize.SubmissionLower.AxisBill89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

structure Rows (P:Jet) (b j x y:ℕ) : Prop where
  tot : jetDegree P ≤ b
  top : P.natDegree ≤ j
  fst : axis P 0 ≤ x
  snd : axis P 1 ≤ y

variable {b j x y k:ℕ}

theorem source {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {W:ℕ} (a:P ∈ rectEvaluated Crt word plan W box) : Rows P 4104 900 401000 90000 := by
  have cap := K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word plan W box a)
  have x:= KoalaRect.rectEvaluated_axis Crt word a
  refine ⟨(jetDegree_le ..).mpr (fun j i n=>(cap j i n).1),?_,
    (axis_le ..).mpr (fun j i=>x j i 0), (axis_le ..).mpr (fun j i=>x j i 1)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_contra hn
  exact hj.not_ge (cap j i hn).2.1

theorem retained {h:ℕ} (lhs:0<h) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179545 envelope q)
    {W:ℕ} (w:W<plan.m*179545)
    (a:P ∈ rectEvaluated Crt word plan W box) :
    OrderAt q P (rectPower 179545 h plan W) := by
  let r:=(plan.m*179545-1-W)/(2*h)
  have eq:rectPower 179545 h plan W=r+1:=Nat.add_comm ..
  have can:r+1<K1.p:=by
    have t : r≤plan.m*179545-1-W:=Nat.div_le_self ..
    have l:plan.m*179545<K1.p:=by decide
    omega
  have cut : W+2*h*r < plan.m*179545 := by
    have t:r*(2*h) ≤ plan.m*179545-1-W:=Nat.div_mul_le_self ..
    rw [mul_comm (2*h)]
    omega
  rw [eq]
  exact TerminalBanks.retained_order Crt word geo pass
    (by unfold TerminalBanks.inside; decide) can cut
    (KoalaRect.rectEvaluated_le Crt word plan W box a)

theorem Rows.cap (m:Rows P b j x y) (i:ℕ) (nz:P.coeff i ≠ 0) : (P.coeff i).natDegree + i ≤ b :=
  ((jetDegree_le ..).mp m.tot i _) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz)

theorem Rows.axcap (m:Rows P b j x y) (i:ℕ) (z:Fin 2) :
    axisDegree (P.coeff i) z ≤ ![x,y] z := by
  apply (axisDegree_le_iff ..).mpr
  intro l
  fin_cases z
  · exact (axis_le ..).mp m.fst i l
  · exact (axis_le ..).mp m.snd i l

theorem order_add (a:OrderAt q P k) (b:OrderAt q Q k) : OrderAt q (P+Q) k := by
  intro z v atz
  rw [fibreRow,Polynomial.map_add]
  exact Submodule.add_mem _ (a z v atz) (b z v atz)

theorem order_mul (a:OrderAt q P k) (Q:Jet) : OrderAt q (Q*P) k := by
  intro z v atz
  rw [fibreRow,Polynomial.map_mul]
  exact Ideal.mul_mem_left _ _ (a z v atz)

theorem Rows.zero : Rows 0 b j x y := by
  constructor <;> simp [jetDegree,PadeNativeQuotient.axis]

theorem Rows.mono {b' j' x' y':ℕ} (a:Rows P b j x y)
    (u:b≤b') (v:j≤j') (w:x≤x') (z:y≤y') : Rows P b' j' x' y' :=
  ⟨le_trans a.tot u, le_trans a.top v, le_trans a.fst w, le_trans a.snd z⟩

theorem Rows.add (a:Rows P b j x y) (c:Rows Q b j x y) : Rows (P+Q) b j x y := by
  have cap (i:Fin 2) (u:ℕ) (ap:axis P i≤u) (cq:axis Q i≤u) : axis (P+Q) i≤u:=by
    unfold PadeNativeQuotient.axis at *
    rw [map_add]
    exact MvPolynomial.degreeOf_add_le .. |>.trans (max_le ap cq)
  refine ⟨?_,natDegree_add_le _ _ |>.trans (max_le a.top c.top),cap _ _ a.fst c.fst,cap _ _ a.snd c.snd⟩
  unfold jetDegree
  rw [map_add]
  exact MvPolynomial.totalDegree_add _ _ |>.trans (max_le a.tot c.tot)

theorem Rows.mul {b' j' x' y':ℕ} (a:Rows P b j x y) (c:Rows Q b' j' x' y') :
    Rows (P*Q) (b+b') (j+j') (x+x') (y+y') := by
  by_cases pn:P=0
  · rw [pn,zero_mul];exact Rows.zero
  by_cases qn:Q=0
  · rw [qn,mul_zero];exact Rows.zero
  constructor
  · rw [jetDegree_mul pn qn];exact Nat.add_le_add a.tot c.tot
  · rw [natDegree_mul pn qn];exact Nat.add_le_add a.top c.top
  · rw [axis_mul pn qn];exact Nat.add_le_add a.fst c.fst
  · rw [axis_mul pn qn];exact Nat.add_le_add a.snd c.snd

theorem axis_C (F:Equation) (z:Fin 2) : axis (C F) z = axisDegree F z := by
  apply le_antisymm
  · apply (axis_le ..).mpr
    intro i j
    cases i
    · simpa only [coeff_C_zero] using (axisDegree_le_iff ..).mp (le_refl (axisDegree F z)) j
    · simp
  · apply (axisDegree_le_iff ..).mpr
    intro i
    simpa only [coeff_C_zero] using (axis_le ..).mp (le_refl (axis (C F) z)) 0 i

end Research6966.AxisWitness89
end

