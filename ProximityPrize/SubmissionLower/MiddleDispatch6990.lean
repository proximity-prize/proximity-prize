import ProximityPrize.SubmissionLower.MiddleFund6990
import ProximityPrize.SubmissionLower.MiddleOneRescue6990
import ProximityPrize.SubmissionLower.MiddleGrouped6990
import ProximityPrize.SubmissionLower.Band78_O2SmallDegen
import ProximityPrize.SubmissionLower.Port79_01

/-! Pay the five concrete exceptional rows using the checked graph and seed
cases of math_7_exception. Source attribution is preserved in MiddleGrouped,
MiddleOneRescue and MiddleFund, from gunjoh001's Apache-2.0 8991a39f. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleDispatch6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation atX graphEval jetAt)
open K1_14_1 (CRTLift PoleData nodeL MarkResidues)
open K1_14_3 (Surface)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open Lower6960.Far6978RescueGeometry (Model Family)
open MiddleRescueHooks6990 (exception)
open MiddleGross6990 (Piece)
open MiddleGrouped6990 (rows)
open Koala6978.Band78.Order2Small (residual6990 caseB_equation6990)
open WideRows6990 (Rows)
open Layer89.Ninety (Point Above grade)
open Koala6971.Order2 (jacDet)
open Research6966
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

private def choice (a s : ℕ) : Fin 16 :=
  if a = 2 then (if s ≤ 11 then 0 else if s ≤ 15 then 1 else if s ≤ 31 then 2 else 3)
  else if a = 3 then (if s ≤ 14 then 4 else if s ≤ 47 then 5 else if s ≤ 56 then 6 else 7)
  else if a = 4 then (if s ≤ 34 then 8 else 9)
  else if a = 5 then (if s ≤ 53 then 10 else 11)
  else if a = 6 then (if s ≤ 48 then 12 else if s ≤ 56 then 13 else 14)
  else 15

private def affCap (s : ℕ) : ℕ :=
  if s ≤ 35 then 35 else if s ≤ 53 then 53 else if s ≤ 54 then 54
  else if s ≤ 72 then 72 else 74
private def affFee (s : ℕ) : ℕ := Koala6978.NativeAffineShave.tightAffineFee 179526 133690 (affCap s)

private theorem cap_lt75 (k : Fin 5) (a : Fin 7) : MiddleCommon6990.cap k a < 75 := by
  fin_cases k <;> fin_cases a <;> decide +kernel

private theorem choose_paid (k : Fin 5) (a : Fin 7) :
    ∀ s : Fin 75, 0 < s.val → s.val ≤ MiddleCommon6990.cap k a →
      (0 < a.val →
        (rows (choice (a.val+1) s.val)).a = a.val+1 ∧
        (rows (choice (a.val+1) s.val)).low ≤ s.val ∧ s.val ≤ (rows (choice (a.val+1) s.val)).high ∧
        ((rows (choice (a.val+1) s.val)).price ≤ MiddleFund6990.ceiling k ∨
          ∃ e ∈ MiddleCredits6990.cuts k, Above e ⟨a.val+1,1,s.val⟩)) ∧
      (a.val = 0 → s.val ≤ affCap s.val ∧
        (affFee s.val ≤ MiddleFund6990.ceiling k ∨
          ∃ e ∈ MiddleCredits6990.cuts k, Above e ⟨a.val+1,1,s.val⟩)) := by
  fin_cases k <;> fin_cases a <;> decide +kernel

private theorem budget_check (i : Fin 16) :
    let r := rows i
    2 ≤ r.a ∧ 0 < r.high ∧ (2*r.a-1)*r.high < p ∧
      (∀ k, MiddleOneRescue6990.capPair r.a r.high r.outDegree r.outSeed k < p) ∧
      0 < r.outSeed ∧ r.outSeed ≤ 2526 ∧ r.outDegree ≤ 235 ∧
      MiddleOneRescue6990.fee r.a r.high r.outDegree r.outSeed ≤ r.price ∧ r.price ≤ 4419869570025610 := by
  fin_cases i <;> decide +kernel

private theorem fee_ok (R : Rows F Crt) (k : Fin 5) {fee : ℕ}
    (top : fee ≤ 4419869570025610)
    (h : fee ≤ MiddleFund6990.ceiling k ∨ MiddleCredits6990.qualifies R k) :
    fee ≤ MiddleFund6990.rescueFee (MiddleFund6990.switch R) k := by
  unfold MiddleFund6990.rescueFee
  split
  next => exact top
  next no =>
    exact h.resolve_right (fun yes => no ((MiddleFund6990.switch_spec R k).mpr yes))

theorem plane_fee (G : Jet) (prime : Prime G) (slope : G.natDegree = 1)
    (affine : jetDegree G = 1) (hi : M.overhead.toNat ≤ 2619)
    (W : ℕ) (small : W < p) (bounded : seedDegree G ≤ W) :
    (Γ.filter (fun z => jetAt G (M.label z) (F.scalar z) = 0)).card ≤
      Koala6978.NativeAffineShave.tightAffineFee 179526 133690 W := by
  let T := Γ.filter (fun z => jetAt G (M.label z) (F.scalar z) = 0)
  obtain ⟨graph,N,gp,eq,deg⟩ := Research6969.HelperGraph.of_prime prime slope
  let ev (z : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))
    (atX (F.scalar z).derivative)
  let q (z : K) : Surface := ⟨RingHom.ker (ev z),RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h => h⟩
    rw [eq]
    exact (mem_filter.mp hz).2
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) W := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((seedDegree_le G W).mp bounded j i)
  exact Koala6978.NativeAffineShave.price_floor_tight F (filter_subset _ _) N gp
    (deg.trans affine) W cap small 133690 (by omega) (by decide) (by decide) (by decide) own

def DegeneratePieces (R : Rows F Crt) : Prop :=
  ∀ (k : Fin 5) (i : Fin 16), Prime (R.exception k) →
    (R.exception k).natDegree = 1 → jacDet (R.exception k) = 0 →
    jetDegree (R.exception k) = (rows i).a →
    (rows i).low ≤ seedDegree (R.exception k) → seedDegree (R.exception k) ≤ (rows i).high →
    Nonempty (Piece F Crt (exception R k) (rows i).price 235 2526)

/- Keep the small Jacobian-zero equation from caseB_equation6990 until its
   residual is paid. Only the union needs the common packet dimensions. -/
private theorem budget_checkB (i : Fin 16) :
    let r := rows i
    let b := r.a + (r.a-1)*(r.a+2)
    let v := (r.a+2)*r.high
    r.a ≤ 7 ∧ r.high ≤ 74 ∧
      (∀ k, MiddleOneRescue6990.capPair r.a r.high b v k < p) ∧
      0 < v ∧ v ≤ 2526 ∧ b ≤ 235 ∧
      MiddleOneRescue6990.fee r.a r.high b v + residual6990 r.a r.high ≤ r.price := by
  fin_cases i <;> decide +kernel

theorem degenerate_pieces (R : Rows F Crt)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    DegeneratePieces R := by
  intro k i prime slope jac jet _ seed
  let G := R.exception k
  let T := exception R k
  have sub : T ⊆ Γ := filter_subset _ _
  have roots (z : K) (hz : z ∈ T) : jetAt G (M.label z) (F.scalar z) = 0 :=
    (mem_filter.mp hz).2
  obtain ⟨ha,hs,char,_⟩ := budget_check i
  obtain ⟨ha7,hs74,caps,vp,vl,bl,fee⟩ := budget_checkB i
  obtain ⟨T₀,sub₀,H,nonzero,hd,hw,on,rest⟩ :=
    caseB_equation6990 F sub hi ha ha7 hs hs74 prime slope jet seed jac roots
  have shape : RowCaps G (MiddleOneRescue6990.graphShape (rows i).a (rows i).high) :=
    MiddleOneRescue6990.graphShape_caps slope jet.le seed
  obtain ⟨Q⟩ := MiddleOneRescue6990.of_equation F Crt (sub₀.trans sub) hi safe res
    prime.irreducible prime ha hs slope shape char caps vp (vl.trans (by decide))
    nonzero hd hw (fun z hz => roots z (sub₀ hz)) on
  let Qrest : Piece F Crt (T \ T₀) (residual6990 (rows i).a (rows i).high) 0 0 :=
    Piece.of_card rest
  have cover : T ⊆ T₀ ∪ (T \ T₀) := by
    intro z hz
    by_cases h : z ∈ T₀
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
  exact ⟨MiddleRescueHooks6990.Piece.weaken ((Q.union Qrest).restrict cover) fee
    (by simpa only [add_zero] using bl) (by simpa only [add_zero] using vl)⟩

theorem exceptions_of (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) (degen : DegeneratePieces R) :
    MiddleFund6990.Exceptions R := by
  intro k
  rcases R.common_caps k lo hi with unit | ⟨ir,_,slope,jetPos,jetSmall,seedPos⟩
  · exact ⟨MiddleRescueHooks6990.Piece.weaken (Piece.of_card (T := exception R k) (fee := 0)
      (by simp [exception,unit,jetAt])) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  let G := R.exception k
  change 1 ≤ jetDegree G at jetPos
  change jetDegree G ≤ 7 at jetSmall
  let a : Fin 7 := ⟨jetDegree G - 1,
    (Nat.sub_le_sub_right jetSmall 1).trans_lt (by decide : 7 - 1 < 7)⟩
  have jet : jetDegree G = a.val+1 := (Nat.sub_add_cancel jetPos).symm
  have width := MiddleCommon6990.common_bound R k a lo hi jet
  have cap := cap_lt75 k a
  let s : Fin 75 := ⟨seedDegree G,width.trans_lt cap⟩
  have check := choose_paid k a s seedPos width
  have qualified (h : ∃ e ∈ MiddleCredits6990.cuts k, Above e ⟨a.val+1,1,s.val⟩) :
      MiddleCredits6990.qualifies R k := by
    obtain ⟨e,mem,b⟩ := h
    refine ⟨e,mem,?_⟩
    change Above e (grade G)
    rw [Layer89.Ninety.grade,jet,slope]
    exact b
  by_cases affine : a.val = 0
  · obtain ⟨le,pay⟩ := check.2 affine
    have sp : affCap s.val < p := by unfold affCap; split_ifs <;> decide
    have linear : jetDegree G = 1 := by omega
    have bound := plane_fee (F := F) G ir.prime slope linear hi (affCap s.val) sp le
    have maximum : affFee s.val ≤ 4419869570025610 := by unfold affFee affCap; split_ifs <;> decide +kernel
    have final := fee_ok R k maximum (pay.imp_right qualified)
    exact ⟨MiddleRescueHooks6990.Piece.weaken (Piece.of_card bound) final
      (Nat.zero_le _) (Nat.zero_le _)⟩
  · let i := choice (a.val+1) s.val
    obtain ⟨da,lb,ub,pay⟩ := check.1 (Nat.pos_of_ne_zero affine)
    obtain ⟨ha,hs,char,caps,vp,vl,bl,charge,price⟩ := budget_check i
    have final := fee_ok R k price (pay.imp_right qualified)
    have shape : RowCaps G (MiddleOneRescue6990.graphShape (rows i).a (rows i).high) :=
      MiddleOneRescue6990.graphShape_caps slope (jet.trans da.symm).le ub
    by_cases jac : jacDet G = 0
    · obtain ⟨Q⟩ := degen k i ir.prime slope jac (jet.trans da.symm) lb ub
      exact ⟨MiddleRescueHooks6990.Piece.weaken Q final le_rfl le_rfl⟩
    have sub : exception R k ⊆ Γ := filter_subset _ _
    have roots (z : K) (hz : z ∈ exception R k) : jetAt G (M.label z) (F.scalar z) = 0 := (mem_filter.mp hz).2
    obtain ⟨H,hn,hd,hw,on⟩ := MiddleGrouped6990.equation i F sub Crt (by omega) hi safe res
      ir.prime slope jac (jet.trans da.symm) lb ub roots
    obtain ⟨Q⟩ := MiddleOneRescue6990.of_equation F Crt sub hi safe res ir ir.prime ha hs slope shape
      char caps vp (vl.trans (by decide)) hn hd hw roots on
    exact ⟨MiddleRescueHooks6990.Piece.weaken Q (charge.trans final) bl vl⟩

theorem exceptions (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    MiddleFund6990.Exceptions R :=
  exceptions_of R lo hi safe res (degenerate_pieces R hi safe res)

theorem window_of_finish
    (finish : ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
      {F : Family M Γ} {D : PoleData M.overhead.toNat} (Crt : CRTLift D),
      2390 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2619 →
      MiddleGross6990.Packet F Crt → Γ.card ≤ 274758629620597812) :
    Koala6979.Part01.WindowBound 2390 2619 274758629620597812 :=
  MiddleFund6990.window_of (fun R lo hi safe res => exceptions R lo hi safe res) finish

#print axioms degenerate_pieces
#print axioms exceptions
#print axioms window_of_finish

end
end Koala6978.Band78A1.MiddleDispatch6990
