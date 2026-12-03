import ProximityPrize.SubmissionLower.CP_CubicContactSites
import ProximityPrize.SubmissionLower.CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_CubicContactWindows
import ProximityPrize.SubmissionLower.CP_CubicPowerRules
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_Batch_LightPacketRates_5267db97e8e24eda
import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46
set_option Elab.async false

-- merge9 module CP_CubicContactCount
section Merged_CP_CubicContactCount
set_option Elab.async false


section Port_MixedCubicMarkedNodes

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicMarkedNodes
noncomputable section
open Finset Polynomial K1_14
open MixedCubicElimination (law JetRow)
open MixedCubicPrepare (fibre)
open MixedCubicFibre (Box Poly)
open CurvatureSquares (Ordinate zView ordEval)
open scoped Polynomial Classical BigOperators

private def mon (y j t : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (![y,j,t] : Fin 3 → ℕ)

private def encode (f : L[X][X]) (degree slope width : ℕ) : Poly :=
  ∑ y∈range (degree+1),∑ z∈range (width+1),MvPolynomial.monomial (mon y slope z) ((f.coeff y).coeff z)

private theorem inside (f : L[X][X]) (degree slope width : ℕ)
    (total : degree+slope ≤ 3) (linear : slope ≤ 1) : encode f degree slope width ∈ Box 3 1 width := by
  apply Submodule.sum_mem; intro y hy
  apply Submodule.sum_mem; intro z hz
  apply (MvPolynomial.monomial_mem_restrictSupport L).mpr
  left
  change y+slope≤3 ∧ slope≤1 ∧ z≤width
  have := mem_range.mp hy; have := mem_range.mp hz
  omega

private theorem read_encode (f : L[X][X]) (degree slope width : ℕ) (fd : f.natDegree≤degree)
    (cap : ∀ i,(f.coeff i).natDegree≤width) (t y v : L) :
    MvPolynomial.eval (![y,v,t] : Fin 3 → L) (encode f degree slope width) =
      f.eval₂ (evalRingHom t) y*v^slope := by
  rw [eval₂_eq_sum_range' _ (n:=degree+1) (by omega),sum_mul]
  simp only [encode,map_sum]
  apply sum_congr rfl;intro i _
  change _ = (f.coeff i).eval t * y^i*v^slope
  rw [eval_eq_sum_range' (n:=width+1) (by have := cap i; omega),sum_mul,sum_mul]
  apply sum_congr rfl; intro z _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]
  change _*(y^i*v^slope*t^z)=_*t^z*y^i*v^slope
  ring

private def shifted (P : Ordinate) (x w : L) := taylor (C w) (fibre x P)

private theorem cap (P : Ordinate) (x w : L) (i : ℕ) :
    ((shifted P x w).coeff i).natDegree ≤ (zView P).natDegree := by
  unfold shifted
  rw [taylor_coeff,eval_eq_sum_range]; apply natDegree_sum_le_of_forall_le; intro j _
  rw [hasseDeriv_coeff, ← map_pow, ← nsmul_eq_mul]
  apply (natDegree_mul_C_le ..).trans; apply (natDegree_smul_le ..).trans
  simp only [fibre, coe_mapRingHom, coeff_map, coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans (CurvatureSquares.coeff_caps ..).2

private def native (A B : Ordinate) (x w : L) (v : ℕ) := encode (shifted A x w) 2 1 v - encode (shifted B x w) 3 0 v

private theorem evaluate (A B : Ordinate) (x w : L) (v : ℕ) (ac : A.natDegree≤2) (bc : B.natDegree≤3)
    (aw : (zView A).natDegree≤v) (bw : (zView B).natDegree≤v) (t y speed : L) :
    MvPolynomial.eval (![y,speed,t] : Fin 3 → L) (native A B x w v) =
      (fibre x A).eval₂ (evalRingHom t) (w+y)*speed-(fibre x B).eval₂ (evalRingHom t) (w+y) := by
  have degree (P : Ordinate) : (shifted P x w).natDegree≤P.natDegree := (natDegree_taylor ..).le.trans natDegree_map_le
  have rd (P : Ordinate) : (shifted P x w).eval₂ (evalRingHom t) y = (fibre x P).eval₂ (evalRingHom t) (w+y) := by
    simp only [shifted, ← eval_map, map_taylor,coe_evalRingHom, eval_C, taylor_eval,add_comm y w]
  rw [native,map_sub,read_encode _ _ _ _ ((degree A).trans ac) (fun i => (cap A x w i).trans aw),
    read_encode _ _ _ _ ((degree B).trans bc) (fun i => (cap B x w i).trans bw),rd,rd,pow_one,pow_zero,mul_one]

private theorem live (A B : Ordinate) (x w : L) (v : ℕ) (an : A≠0) (ir : Irreducible (law A B))
    (ac : A.natDegree≤2) (bc : B.natDegree≤3) (aw : (zView A).natDegree≤v) (bw : (zView B).natDegree≤v) :
    native A B x w v≠0 := by
  intro zero
  have vanish (t y speed : L) := evaluate A B x w v ac bc aw bw t (y-w) speed
  simp only [zero,map_zero,add_sub_cancel] at vanish
  have vanB (t y : L) : (fibre x B).eval₂ (evalRingHom t) y=0 := by simpa using (vanish t y 0).symm
  have allZero (P : L[X][X]) (ev : ∀ t y,P.eval₂ (evalRingHom t) y=0) : P=0 := by
    apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro i; rw [coeff_zero]
    apply Polynomial.funext; intro t; rw [eval_zero]
    have eq : P.map (evalRingHom t)=0 := Polynomial.funext (fun y => by simpa only [eval_map,eval_zero] using ev t y)
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using congrArg (fun p : L[X] => p.coeff i) eq
  exact (MixedCubicPrepare.fibre_live A B an ir x).elim
    (fun yes => yes (allZero _ (fun t y => by simpa only [one_mul,mul_one,vanB,sub_zero] using (vanish t y 1).symm)))
    (fun yes => yes (allZero _ vanB))

/-- The common-row constructor receives the actual primitive cubic at an
ordinary node, with the three degree bounds used by the rank check. -/
def ordinary (A B : Ordinate) (x w : L) (v : ℕ) (an : A≠0) (ir : Irreducible (law A B))
    (ac : A.natDegree≤2) (bc : B.natDegree≤3) (aw : (zView A).natDegree≤v) (bw : (zView B).natDegree≤v)
    (J l U m drop : ℕ) (pos : 0<l) (yFit : 3≤J-drop) (gain : drop≤m-l) (tags : v≤U) :
    MixedCubicMiss.CodeNode J l U where
  x := x
  w := w
  hitOrder := m
  removed := drop
  withinCap := by omega
  withinGain := gain
  G := native A B x w v
  live := live A B x w v an ir ac bc aw bw
  jointDegree := 3
  slopeDegree := 1
  tagDegree := v
  fibreBox := Submodule.sub_mem _ (inside _ 2 1 _ (by decide) (by decide)) (inside _ 3 0 _ (by decide) (by decide))
  jointFit := yFit
  slopeFit := pos
  tagFit := tags

theorem ordinary_site (A B : Ordinate) (x w : L) (v : ℕ) (an : A≠0) (ir : Irreducible (law A B))
    (ac : A.natDegree≤2) (bc : B.natDegree≤3) (aw : (zView A).natDegree≤v) (bw : (zView B).natDegree≤v)
    (J l U m drop : ℕ) (pos : 0<l) (yFit : 3≤J-drop) (gain : drop≤m-l) (tags : v≤U)
    (Q : JetRow) (paid : (MixedCubicSharedRow.Node.fibre (ordinary A B x w v an ir ac bc aw bw
      J l U m drop pos yFit gain tags)).Miss Q)
    (t : L) (S : L[X]) (onLaw : ordEval t S A*S.derivative=ordEval t S B) :
    MixedCubicLedger.Site t S Q (law A B) x 1 0 0 := by
  have atX := MixedCubicPrepare.at_node x t S
  have eq := congrArg (Polynomial.eval x) onLaw
  rw [eval_mul,atX,atX] at eq
  have vanish := paid t (S.eval x-w) (S.derivative.eval x) (by
    change MvPolynomial.eval _ (native A B x w v)=0
    rw [evaluate A B x w v ac bc aw bw,add_sub_cancel,eq,sub_self])
  apply Or.inr
  refine ⟨rfl, ?_⟩
  rw [pow_one,dvd_iff_isRoot, IsRoot.def]
  have hom : (evalRingHom x).comp (MixedCubicChart.word t S) =
      MixedCubicChart.read (RingHom.id L) t x (S.eval x) (S.derivative.eval x) := by
    rw [←MixedCubicChart.read_word,MixedCubicChart.natural]
    rw [show (evalRingHom x).comp C = RingHom.id L from RingHom.ext (fun z => eval_C ..)]
    simp only [coe_evalRingHom,eval_C,eval_X]
  change (evalRingHom x) ((MixedCubicChart.word t S) Q) = 0
  rw [show (evalRingHom x) ((MixedCubicChart.word t S) Q) = _ from RingHom.congr_fun hom Q]
  simpa only [ordinary, add_sub_cancel] using vanish

open MixedCubicPole (Local incl base parameter atTag)

private theorem received_transfer (t x w : L) (Q : JetRow) (n : ℕ) :
    (Polynomial.X^n ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 Q) ↔
      Polynomial.X^n ∣ MixedCubicChart.chart (base t) (parameter t) x (C (base t w)) 1 Q := by
  let μ := MvPolynomial.map (σ:=Fin 2) (incl t)
  let φ : (MixedCubicChart.Aux (L[X]))[X] →+* (MixedCubicChart.Aux (Local t))[X] := mapRingHom μ
  let c₁ : L[X] →+* (MixedCubicChart.Aux (L[X]))[X] := C.comp MvPolynomial.C
  let c₂ : Local t →+* (MixedCubicChart.Aux (Local t))[X] := C.comp MvPolynomial.C
  have pc (a : L[X]) : φ (c₁ a)=c₂ (incl t a) := by simp [φ,μ,c₁,c₂]
  have px : φ Polynomial.X=Polynomial.X := Polynomial.map_X _
  have pu (i : Fin 2) : φ (C (MvPolynomial.X i))=C (MvPolynomial.X i) := by simp [φ,μ]
  have maps : φ.comp (c₁.comp C) = c₂.comp (base t) := RingHom.ext (fun z => pc (C z))
  have natural : φ.comp (MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1) =
      MixedCubicChart.chart (base t) (parameter t) x (C (base t w)) 1 := by
    dsimp only [MixedCubicChart.chart]
    refine (MixedCubicChart.natural (R := (MixedCubicChart.Aux (L[X]))[X])
      (S := (MixedCubicChart.Aux (Local t))[X]) (c₁.comp C) _ _ _ _ φ).trans ?_
    rw [maps]
    simp only [pow_one,derivative_C,Polynomial.map_zero,Polynomial.map_C,zero_add,Nat.cast_one,
      Nat.sub_self,pow_zero,one_mul,map_add,map_mul,px,pu]
    rw [show φ (c₁ (Polynomial.X : L[X]))=c₂ (parameter t) from pc _,show φ (c₁ (C x))=c₂ (base t x) from pc _,
      show φ (C (MvPolynomial.C (C w)))=C (MvPolynomial.C (base t w)) from pc _]
  have inj : Function.Injective μ := MvPolynomial.map_injective _ (IsLocalization.injective (Local t)
    (MixedCubicPole.prime t).primeCompl_le_nonZeroDivisors)
  have rel := RingHom.congr_fun natural Q
  change φ _ = _ at rel
  rw [←rel]
  constructor
  · intro cut
    simpa only [map_pow,px] using _root_.map_dvd φ cut
  · intro cut
    apply X_pow_dvd_iff.mpr; intro j hj
    have zero := X_pow_dvd_iff.mp cut j hj
    exact inj ((coeff_map ..).symm.trans (zero.trans (map_zero μ).symm))

/-- A retained hit contributes its interpolated order after stripping, at
its actual native cost (at most three). This also applies to unused true hits. -/
theorem hit_site (t x w : L) (S : L[X]) (Q G : JetRow) (m : ℕ) (hit : S.eval x=w)
    (paid : Polynomial.X^m ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 Q)
    (noFourth : ¬Polynomial.X^4 ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 G) :
    ∃ cost ≤ 3, (Polynomial.X^cost ∣ MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 G) ∧
      ∀ j,MixedCubicLedger.Site t S Q G x m cost j := by
  let native := MixedCubicChart.chart C (Polynomial.X : L[X]) x (C (C w)) 1 G
  have live : native≠0 := fun z => noFourth (by change Polynomial.X^4∣native; rw [z]; exact dvd_zero _)
  let k := native.rootMultiplicity 0
  have dv : Polynomial.X^k∣native := by simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd native 0
  have stop : ¬Polynomial.X^(k+1)∣native := by simpa only [map_zero,sub_zero] using pow_rootMultiplicity_not_dvd live 0
  have small : k≤3 := by by_contra! big; exact noFourth ((pow_dvd_pow _ (show 4≤k by omega)).trans dv)
  refine ⟨k,small,dv,fun _ => Or.inl ⟨1,C (base t w),?_,?_,(received_transfer t x w Q m).mp paid⟩⟩
  · rw [pow_one,X_dvd_iff,coeff_sub,taylor_coeff_zero,hit,Polynomial.map_C,coeff_C_zero]
    rw [show atTag t (base t w)=w from RingHom.congr_fun (MixedCubicPole.at_base t) w, sub_self]
  · exact fun overCap => stop ((received_transfer t x w G (k+1)).mpr overCap)

#print axioms hit_site
#print axioms ordinary_site
end
end Research6977.MixedCubicMarkedNodes

end Port_MixedCubicMarkedNodes

section Port_MixedCubicMarkedPoles

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicMarkedPoles
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1
open MixedCubicRationalSite (Centre Pole width)
open MixedCubicLayer (plane)
open MixedCubicPole (Local atTag base parameter)
open MixedCubicElimination (law JetRow)
open CurvatureSquares (Ordinate)
open scoped Polynomial Classical BigOperators

private def linear (x : L) (k : ℕ) (a b : L[X]) : plane :=
  (taylor x a).map C + C (Polynomial.X^k)*(taylor x b).map C

private theorem linear_width (x : L) (k : ℕ) (a b : L[X]) : width (linear x k a b) ≤ k := by
  unfold linear width
  rw [map_add,map_mul,Bivariate.swap_map_C,Bivariate.swap_C,Bivariate.swap_map_C]
  apply (natDegree_add_le ..).trans
  apply max_le
  · simp
  · apply natDegree_mul_le.trans
    simp [natDegree_pow]

private theorem linear_at (x t : L) (k : ℕ) (a b : L[X]) :
    (linear x k a b).map (evalRingHom t) = taylor x (a+C (t^k)*b) := by
  have lift (f : L[X]) : (f.map C).map (evalRingHom t) = f := by
    rw [Polynomial.map_map, show (evalRingHom t).comp C = RingHom.id L by ext1 z; exact eval_C .., map_id]
  simp only [linear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,coe_evalRingHom,eval_pow,eval_X,
    lift,map_add,taylor_mul,taylor_C]

def power (i : Fin 2) : ℕ := if i=0 then 1 else p
private theorem seed (z : K) (i : Fin 2) : seedPair z i = (algebraMap K L z)^(power i) := by
  fin_cases i <;> simp [seedPair,power]

/-- The two physical-chart coefficients remain affine in the corresponding
seed power when the marked polynomial is replaced by (word - off)/loc. -/
def centre {h : ℕ} (D : PoleData h) (i : Fin 2) (x : L) (loc off : L[X]) : Centre (power i) where
  atX := x
  denom := linear x (power i) (loc*D.constant i) (loc*D.slope i)
  numer := linear x (power i) (-(off*D.constant i)) (-(D.offset i+off*D.slope i))
  denomBound := linear_width ..
  numerBound := linear_width ..

private theorem coprime_live {a b : L[X]} (cop : IsCoprime a b) {x : L}
    (root : b.eval x = 0) : a.eval x ≠ 0 := by
  intro dead
  obtain ⟨u,v,eq⟩ := cop
  have bad := congrArg (Polynomial.eval x) eq
  simp [dead,root] at bad

theorem legal {h : ℕ} (D : PoleData h) (removed : Finset I)
    (reg : ∀ i j,(D.block i).eval (nodeL j)≠0) (i : Fin 2) (x : L) (atPole : (D.block i).IsRoot x)
    (z : K) (S₀ : K[X]) (marks : MarkResidues D z S₀) (loc off S : L[X])
    (locator : loc=FrobeniusLocator.locator nodeL removed) (short : liftPoly S₀=off+loc*S) :
    let c := centre D i x loc off
    let t := algebraMap K L z
    (c.denom.coeff 0).eval t ≠ 0 ∧
      Polynomial.X^((D.block i).rootMultiplicity (x:L)) ∣
        c.denom.map (evalRingHom t)*taylor x S - c.numer.map (evalRingHom t) := by
  intro c t
  let r := residueAt D i (t^(power i))
  have mr := marks i
  rw [seed] at mr
  have unit : loc.eval x ≠ 0 := by
    rw [locator,FrobeniusLocator.locator,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j _
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (fun eq => reg i j (eq ▸ atPole))
  have dr : c.denom.map (evalRingHom t) = taylor x (loc*r) := by
    rw [show c.denom=linear x (power i) (loc*D.constant i) (loc*D.slope i) from rfl,linear_at]
    congr 1
    dsimp [r,residueAt]; ring
  have nr : c.numer.map (evalRingHom t) = taylor x (-(C (t^(power i))*D.offset i + off*r)) := by
    rw [show c.numer=linear x (power i) _ _ from rfl,linear_at]
    congr 1
    dsimp [r,residueAt]; ring
  constructor
  · have const := congrArg (fun f : L[X] => f.coeff 0) dr
    rw [coeff_map,taylor_coeff_zero,eval_mul] at const
    change (evalRingHom t) _ ≠ 0
    rw [const]; exact mul_ne_zero unit (coprime_live mr.1 atPole)
  · rw [dr,nr,←taylor_mul,←map_sub]
    have orig := ((pow_rootMultiplicity_dvd (D.block i) x).trans mr.2)
    rw [short] at orig
    have eq : loc*r*S - -(C (t^(power i))*D.offset i+off*r) =
        residueAt D i ((algebraMap K L z)^(power i))*(off+loc*S)+C ((algebraMap K L z)^(power i))*D.offset i := by
      dsimp only [r,t]; ring
    rw [eq]
    have translated := _root_.map_dvd (taylorAlgHom x).toRingHom orig
    change taylor x ((Polynomial.X-C x)^_) ∣ taylor x _ at translated
    simpa only [taylor_pow,taylor_X_sub_C] using translated

def Points {h : ℕ} (D : PoleData h) (i : Fin 2) := (D.block i).roots.toFinset

theorem multiplicities {h : ℕ} (D : PoleData h) (i : Fin 2) :
    ∑ x∈Points D i,(D.block i).rootMultiplicity (x:L) = h := by
  calc
    _ = (D.block i).roots.card := by simp only [Points,←count_roots,Multiset.toFinset_sum_count_eq]
    _ = h := (IsAlgClosed.splits (D.block i)).natDegree_eq_card_roots.symm.trans (D.degree i)

theorem apart {h : ℕ} (D : PoleData h) : Disjoint (Points D 0) (Points D 1) := by
  apply Finset.disjoint_left.mpr
  intro x left right
  have root (i : Fin 2) (mem : x∈Points D i) : (D.block i).IsRoot x :=
    (mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp mem)
  exact coprime_live D.coprime (root 1 right) (root 0 left)

def pole {h : ℕ} (D : PoleData h) (tiny : h<p) (i : Fin 2) (x : Points D i) (loc off : L[X])
    (r : ℕ) (rp : 0<r) : Pole where
  tagWidth := power i
  centre := centre D i x loc off
  mult := (D.block i).rootMultiplicity (x:L)
  order := r
  orderPos := rp
  positive := (rootMultiplicity_pos (D.monic i).ne_zero).mpr ((mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp x.2))
  live := by
    have pos := (rootMultiplicity_pos (D.monic i).ne_zero).mpr ((mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp x.2))
    have le := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (D.block i) (x:L)) (D.monic i).ne_zero
    rw [natDegree_pow,natDegree_X_sub_C,mul_one,D.degree] at le
    exact (CharP.cast_eq_zero_iff L p _).not.mpr (Nat.not_dvd_of_pos_of_lt pos (le.trans_lt tiny))

/-- On every actual shortened word a paid interpolation condition gives a
native chart of the exact order used by the pole and stripping ledgers. -/
theorem site {h : ℕ} (D : PoleData h) (removed : Finset I)
    (reg : ∀ i j,(D.block i).eval (nodeL j)≠0) (i : Fin 2) (x : Points D i)
    (z : K) (S₀ : K[X]) (marks : MarkResidues D z S₀) (loc off S : L[X])
    (locator : loc=FrobeniusLocator.locator nodeL removed) (short : liftPoly S₀=off+loc*S)
    (r : ℕ) (Q : JetRow) (A B : Ordinate) (an : A≠0) (ir : Irreducible (law A B)) (ac : A.natDegree≤2) (bc : B.natDegree≤3)
    (paid : let c := centre D i x loc off; let t := algebraMap K L z; let k := (D.block i).rootMultiplicity (x:L)
      (c.denom.coeff 0).eval t ≠ 0 → ∃ b : (Local t)[X],
        (∀ s : L[X],Polynomial.X^k ∣ c.denom.map (evalRingHom t)*s-c.numer.map (evalRingHom t) → Polynomial.X^k∣s-b.map (atTag t)) ∧
        Polynomial.X^(k*r) ∣ MixedCubicChart.chart (base t) (parameter t) x b k Q) :
    let t := algebraMap K L z; let k := (D.block i).rootMultiplicity (x:L)
    ∃ cost ≤ 3*k+1, (∃ b : (Local t)[X],Polynomial.X^cost ∣ MixedCubicChart.chart (base t) (parameter t) x b k (law A B)) ∧
      ∀ j,MixedCubicLedger.Site t S Q (law A B) x (k*r) cost j := by
  intro t k
  have root := (mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp x.2)
  have pos := (rootMultiplicity_pos (D.monic i).ne_zero).mpr root
  obtain ⟨good,word⟩ := legal D removed reg i x root z S₀ marks loc off S locator short
  obtain ⟨b,matchWord,contact⟩ := paid good
  let G := MixedCubicChart.chart (base t) (parameter t) x b k (law A B)
  have upper := MixedCubicPoleCredit.primitive t x b A B an ir ac bc k pos
  change ¬Polynomial.X^(3*k+2) ∣ G at upper
  have live : G≠0 := fun dead => upper (by rw [dead]; exact dvd_zero _)
  let cost := G.rootMultiplicity 0
  have div : Polynomial.X^cost ∣ G := by simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd G 0
  have stop : ¬Polynomial.X^(cost+1) ∣ G := by simpa only [map_zero,sub_zero] using pow_rootMultiplicity_not_dvd live 0
  have cap : cost ≤ 3*k+1 := by
    by_contra! overCap
    exact upper ((pow_dvd_pow Polynomial.X (show 3*k+2≤cost by omega)).trans div)
  exact ⟨cost,cap,⟨b,div⟩,fun _ => Or.inl ⟨k,b,matchWord _ word,stop,contact⟩⟩

end
end Research6977.MixedCubicMarkedPoles

end Port_MixedCubicMarkedPoles

section Port_MixedCubicMarkedRow

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Research6977.MixedCubicMarkedRow
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (law JetRow)
open MixedCubicRationalSite (invoice)
open MixedCubicDeepSites (DeepFibre)
open MixedCubicMarkedPoles (Points)
open scoped Classical Polynomial BigOperators

private theorem poleBound (u k r J l U : ℕ) (pos : 0<k) :
    2*invoice u k r J l U ≤ k*poleRate u r J l U := by
  by_cases one : k=1
  · subst k; simpa only [one_mul,poleRate] using (le_max_left (2*invoice u 1 r J l U) (invoice u 2 r J l U))
  apply le_trans _ (Nat.mul_le_mul_left k (le_max_right (2*invoice u 1 r J l U) (invoice u 2 r J l U)))
  simp only [invoice,mul_sum]
  apply sum_le_sum; intro q _
  have z := Nat.mul_le_mul_left (U+u*(J+l-q)+1) (TraceLineArithmetic.layer_bound l k r q (by omega))
  simpa only [Nat.mul_left_comm] using z

open MixedCubicSharedRow (Node)
private def code {a b : Ordinate} {v : ℕ} (x w : I → L) (E H : Finset I)
    (shape : ∀ i:H,DeepFibre a b (x i) (w i) v) (r : Schedule)
    (an : a≠0) (ir : Irreducible (law a b)) (ay : a.natDegree≤2) (by' : b.natDegree≤3)
    (az : (zView a).natDegree≤v) (bz : (zView b).natDegree≤v) (fits : v≤r.U) (i:E) : Node r.J r.l r.U :=
  if hi : i.val∈H then
    .deep ((shape ⟨i,hi⟩).window r.J r.l (r.hit+r.extra) r.alternate r.drop r.alternatePos r.dropFit r.deepFit r.dropGain)
  else
    .fibre (MixedCubicMarkedNodes.ordinary a b (x i) (w i) v an ir ay by' az bz r.J r.l r.U r.hit
      (r.hit-r.l) r.positiveSlope r.ordinaryFit (le_refl _) fits)

/-- One nonzero row realizes all local conditions on the same shortened
words. The sole dimension test depends on site counts, not their positions. -/
theorem produce {h : ℕ} (D : PoleData h) (tiny : h<p)
    (removed H : Finset I) (subH : H ⊆ univ \ removed) (recv : I→L)
    (loc off : L[X]) (locator : loc=FrobeniusLocator.locator nodeL removed)
    (reg : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (a b : Ordinate) (v : ℕ) (shape : ∀ i:H, DeepFibre a b (nodeL i) (recv i) v)
    (an : a≠0) (ir : Irreducible (law a b)) (ay : a.natDegree≤2) (by' : b.natDegree≤3)
    (az : (zView a).natDegree≤v) (bz : (zView b).natDegree≤v)
    (r : Schedule) (fits : v≤r.U) (d W : ℕ) (dp : 0<d) (wp : 0<W)
    (room : r.Room h (univ \ removed).card H.card v d W) :
    ∃ Q : JetRow, Q≠0 ∧ Q.natDegree≤r.l ∧ (MixedCubicElimination.joint Q).natDegree≤r.J ∧
      (MixedCubicElimination.tags Q).natDegree≤r.U ∧ MixedCubicWeight.height d Q<W ∧
      (∀ i∉removed, Polynomial.X^(if i∈H then r.hit+r.extra else r.hit) ∣
        MixedCubicChart.chart C (Polynomial.X : L[X]) (nodeL i) (C (C (recv i))) 1 Q) ∧
      (∀ t S,ordEval t S a*S.derivative=ordEval t S b →
        (∀ i∉removed,i∉H → MixedCubicLedger.Site t S Q (law a b) (nodeL i) 1 0 0) ∧
        ∀ i:H,S.eval (nodeL i)≠recv i → (shape i).linearTerm.eval t≠0 →
          ∀ j,MixedCubicLedger.Site t S Q (law a b) (nodeL i) r.alternate 2 j) ∧
      (∀ z S₀ S,MarkResidues D z S₀ → liftPoly S₀=off+loc*S → ∀ i (x:Points D i),
        let k := (D.block i).rootMultiplicity (x:L)
        let t := algebraMap K L z
        ∃ cost≤3*k+1, (∃ B : (MixedCubicPole.Local t)[X],Polynomial.X^cost ∣
          MixedCubicChart.chart (MixedCubicPole.base t) (MixedCubicPole.parameter t) x B k (law a b)) ∧
          ∀ j,MixedCubicLedger.Site t S Q (law a b) x (k*r.pole) cost j) := by
  let E : Finset I := univ \ removed
  let nodes := code nodeL recv E H shape r an ir ay by' az bz fits
  let poles (s : (i : Fin 2) × ↥(Points D i)) :=
    MixedCubicMarkedPoles.pole D tiny s.1 s.2 loc off r.pole r.polePos
  have blockBound (i : Fin 2) :
      2*(∑ x∈Points D i,invoice (MixedCubicMarkedPoles.power i) ((D.block i).rootMultiplicity x) r.pole r.J r.l r.U) ≤
        h*poleRate (MixedCubicMarkedPoles.power i) r.pole r.J r.l r.U := by
    refine le_trans ?_ (congrArg (· * poleRate (MixedCubicMarkedPoles.power i) r.pole r.J r.l r.U) (MixedCubicMarkedPoles.multiplicities D i)).le
    rw [mul_sum,sum_mul]
    apply sum_le_sum; intro x hx
    exact poleBound _ _ _ _ _ _ ((rootMultiplicity_pos (D.monic i).ne_zero).mpr
      ((mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp hx)))
  have blockBill : 2*(∑ s,invoice (poles s).tagWidth (poles s).mult (poles s).order r.J r.l r.U) ≤
      h*(poleRate 1 r.pole r.J r.l r.U+poleRate p r.pole r.J r.l r.U) := by
    have sumBlock (i : Fin 2) := sum_coe_sort (Points D i) (fun x : L => invoice (MixedCubicMarkedPoles.power i) ((D.block i).rootMultiplicity x) r.pole r.J r.l r.U)
    simp only [poles,MixedCubicMarkedPoles.pole,Fintype.sum_sigma,Fin.sum_univ_two,mul_add]
    rw [sumBlock 0,sumBlock 1]
    simpa [MixedCubicMarkedPoles.power] using Nat.add_le_add (blockBound 0) (blockBound 1)
  have each (i : E) : invoice 0 1 (nodes i).hit r.J r.l r.U + (nodes i).fee =
      if i.val∈H then r.deepFee v else r.ordinaryFee v := by
    by_cases mem:i.val∈H <;> simp [nodes,code,mem,Schedule.deepFee,Schedule.ordinaryFee,
      Node.hit,Node.fee,MixedCubicMiss.CodeNode.missCost,MixedCubicDeepSites.DeepFibre.window,MixedCubicMarkedNodes.ordinary]
  have codeBill : (∑ i,invoice 0 1 (nodes i).hit r.J r.l r.U)+(∑ i,(nodes i).fee)=
      (E.card-H.card)*r.ordinaryFee v+H.card*r.deepFee v := by
    rw [←sum_add_distrib,sum_congr rfl (fun i _ => each i),sum_coe_sort E (fun i : I => if i∈H then r.deepFee v else r.ordinaryFee v)]
    have yes : E.filter (·∈H)=H := by ext i; exact mem_filter.trans (and_iff_right_of_imp (@subH i))
    have no : E.filter (fun i => i∉H)=E \ H := by ext; simp
    rw [sum_ite,yes,no,sum_const,sum_const,card_sdiff_of_subset subH]
    simp [E,add_comm]
  have enough : (∑ s,invoice (poles s).tagWidth (poles s).mult (poles s).order r.J r.l r.U)+
      (∑ i,invoice 0 1 (nodes i).hit r.J r.l r.U)+(∑ i,(nodes i).fee) <
      ∑ q∈range (r.J+1),∑ b∈range (min q r.l+1),(r.U+1)*(W+b-d*q) := by
    change 2*((E.card-H.card)*r.ordinaryFee v+H.card*r.deepFee v)+_ < _ at room
    omega
  obtain ⟨Q,live,sl,jo,ta,height,hits,miss,poleHits⟩ :=
    MixedCubicSharedRow.exists_row d r.J r.l r.U W r.slopeFit dp wp poles nodes enough
  refine ⟨Q,live,sl,jo,ta,height,?_,?_,?_⟩
  · intro i keep
    let idx : E := ⟨i,mem_sdiff.mpr ⟨mem_univ _,keep⟩⟩
    by_cases yes : i∈H <;> simpa [nodes,code,idx,yes,Node.hit,Node.x,Node.w,MixedCubicDeepSites.DeepFibre.window,
      MixedCubicMarkedNodes.ordinary] using hits idx
  · intro t S onLaw
    constructor
    · intro i keep ord
      let idx : E := ⟨i,mem_sdiff.mpr ⟨mem_univ _,keep⟩⟩
      exact MixedCubicMarkedNodes.ordinary_site a b _ _ v an ir ay by' az bz r.J r.l r.U r.hit (r.hit-r.l)
        r.positiveSlope r.ordinaryFit le_rfl fits Q (by simpa only [nodes,code,idx,dite_eq_right ord] using miss idx) t S onLaw
    · intro i missing good j
      let idx : E := ⟨i,subH i.property⟩
      exact (shape i).site ay t S Q onLaw missing good r.alternatePos r.dropFit r.deepFit r.dropGain
        (drop:=r.drop) (U:=r.U) (by simpa only [nodes,code,idx,dite_eq_left i.property] using miss idx) j
  · intro z S₀ S res short i x
    exact MixedCubicMarkedPoles.site D removed reg i x z S₀ res loc off S locator short r.pole Q a b an ir ay by'
      (poleHits ⟨i,x⟩ (algebraMap K L z))

private abbrev φ := algebraMap K L

/-- Agreement sets and all four local witnesses on one row from the model.
The source dimension and weight inputs are numeric. -/
theorem selected_row {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet) (gi : Irreducible G) (gs : G.natDegree=1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2)
    (D : PoleData M.overhead.toNat) (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z)) :
    let v := MixedCubicNative.tagWidth G
    let h := M.overhead.toNat
    (MixedCubicNative.OnCubic M F G).card ≤ 17397674102538474+54001*v ∨
    ∃ (C H : Finset I) (T : Finset K) (S : K → L[X]) (loc off : L[X]) (recv : I → L)
      (a b : Ordinate) (D : PoleData h), C.card<54000 ∧ H⊆univ \ C ∧ T⊆Γ ∧
      (MixedCubicNative.OnCubic M F G).card≤T.card+(C.card+2)*v+H.card*v/21 ∧
      loc=FrobeniusLocator.locator nodeL C ∧ Set.InjOn S (T:Set K) ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+h-C.card) ∧
      a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧ (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      (∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b) ∧
      (∀ i j,(D.block i).eval (nodeL j)≠0) ∧
      (∀ i∈H,Polynomial.X^3 ∣ MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)) ∧
      ∀ (r : Schedule) (W : ℕ),v≤r.U → 0<W → r.Room h (univ \ C).card H.card v (131071+h-C.card) W →
        ∃ Q : JetRow,Q≠0 ∧ Q.natDegree≤r.l ∧ (MixedCubicElimination.joint Q).natDegree≤r.J ∧
          (MixedCubicElimination.tags Q).natDegree≤r.U ∧ MixedCubicWeight.height (131071+h-C.card) Q<W ∧
          ∀ z∈T, let t := φ (M.label z)
            ∃ hits ⊆ univ \ C, hits.card=179720-C.card ∧ (∀ i∈hits,(S z).eval (nodeL i)=recv i) ∧
            (∀ i∉C,(S z).eval (nodeL i)=recv i → ∃ cost≤3,
              (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i)
                (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)) ∧ (3≤cost → i∈H) ∧
              ∀ j,MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) (if i∈H then r.hit+r.extra else r.hit) cost j) ∧
            (∀ i∉C,i∉H → MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) 1 0 0) ∧
            (∃ fail : Finset H,fail.card≤20 ∧ ∀ i∉fail,(S z).eval (nodeL i)≠recv i → ∀ j,
              MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) r.alternate 2 j) ∧
            ∀ i (x:Points D i),let k := (D.block i).rootMultiplicity (x:L)
              ∃ cost≤3*k+1,(∃ B : (MixedCubicPole.Local t)[X],Polynomial.X^cost ∣
                MixedCubicChart.chart (MixedCubicPole.base t) (MixedCubicPole.parameter t) x B k (law a b)) ∧
                ∀ j,MixedCubicLedger.Site t (S z) Q (law a b) x (k*r.pole) cost j := by
  intro v h
  obtain ⟨removed,T,loc,off,S,a,b,_,subT,fee,locator,_,words,an,ay,by',az,bz,ir,onLaw,exit⟩ :=
    MixedCubicDeepSites.selected M F lo hi G gi gs src two
  rcases exit with paid|⟨small,noFourth,cover⟩
  · exact Or.inl paid
  right
  let recv (i : I) := (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
  let E : Finset I := univ \ removed
  let H := E.filter fun i => Polynomial.X ^ 3 ∣ MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X])
    (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)
  have subH : H⊆E := filter_subset ..
  change MixedCubicDeepSites.Guarded H T nodeL recv _ S a b v at cover
  obtain ⟨shape,kept,kt,guards,regular⟩ := cover
  have ks : kept⊆Γ := kt.trans (subT.trans (filter_subset ..))
  have guardFee : (T \ kept).card≤H.card*v/21 := (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm .. ▸ guards)
  have td := card_sdiff_add_card_eq_card kt
  change (MixedCubicNative.OnCubic M F G).card≤T.card+(removed.card+2)*v at fee
  have inj : Set.InjOn S (kept : Set K) := by
    intro z hz y hy eq
    apply F.distinct (ks hz) (ks hy)
    apply Polynomial.map_injective _ φ.injective
    change liftPoly (F.scalar z)=liftPoly (F.scalar y)
    rw [(words z (kt hz)).1,(words y (kt hy)).1,eq]
  refine ⟨removed,H,kept,S,loc,off,recv,a,b,D,small,subH,ks,by omega,locator,inj,
    fun z hz=>words z (kt hz),an,ay,by',az,bz,ir,fun z hz=>onLaw z (kt hz),free,fun i mem=>(mem_filter.mp mem).2,?_⟩
  intro r W fits wp room
  have hp : h<p := (show h≤2328 by dsimp [h];omega).trans_lt (by decide)
  obtain ⟨Q,ql,sl,jo,ta,height,hitRows,ordinaryMiss,poleRows⟩ :=
    produce D hp removed H subH recv loc off locator free a b v shape an ir ay.le by' az bz r fits (131071+h-removed.card) W
      (by omega) wp room
  refine ⟨Q,ql,sl,jo,ta,height,?_⟩
  intro z hz t
  have word := (words z (kt hz)).1
  have mark := F.mark z (ks hz)
  have supply := Finset.le_card_sdiff removed mark.bad.support
  obtain ⟨used,usedSub,usedSize⟩ := exists_subset_card_eq (s:=mark.bad.support \ removed)
    ((Nat.sub_le_sub_right mark.bad.agreement removed.card).trans supply)
  have use (i : I) (iok : i∈used) := mem_sdiff.mp (usedSub iok)
  refine ⟨used,fun i iok => mem_sdiff.mpr ⟨mem_univ _,(use i iok).2⟩,usedSize,?_,?_,?_,?_,?_⟩
  · intro i iok
    have orig := (Polynomial.eval_map_apply (p:=F.scalar z) φ (node i)).trans (congrArg φ (mark.scalar_hits i (use i iok).1))
    change (liftPoly (F.scalar z)).eval (nodeL i) = φ (M.word i) at orig
    rw [word,eval_add,eval_mul] at orig
    have ln : loc.eval (nodeL i)≠0 := by
      rw [locator]; exact fun zero => (use i iok).2 ((FrobeniusLocator.Principal.locator_eval_zero_iff nodeL
        (φ.injective.comp node.injective) removed i).mp zero)
    apply (eq_div_iff ln).mpr; linear_combination orig
  · intro i left hit
    obtain ⟨cost,cap,order,site⟩ := MixedCubicMarkedNodes.hit_site t (nodeL i) (recv i) (S z) Q (law a b) _ hit
      (hitRows i left) (noFourth i left)
    exact ⟨cost,cap,order,fun high=>mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,left⟩,(pow_dvd_pow _ high).trans order⟩,site⟩
  · exact (ordinaryMiss t (S z) (onLaw z (kt hz))).1
  · obtain ⟨fail,size,good⟩ := regular z hz
    exact ⟨fail,size,fun i mem miss => (ordinaryMiss t (S z) (onLaw z (kt hz))).2 i miss (good i mem miss)⟩
  · exact poleRows (M.label z) (F.scalar z) (S z) (res z (ks hz)) word

#print axioms selected_row
#print axioms produce
end
end Research6977.MixedCubicMarkedRow

end Port_MixedCubicMarkedRow

section Port_MixedCubicStripSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

namespace Research6977.MixedCubicStripSum
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (JetRow law)
open MixedCubicMarkedRow (Schedule)
open MixedCubicLedger (Site)
open scoped Polynomial Classical BigOperators

/-- The sum of surviving orders and the orders spent by division together
cover the original orders. -/
private theorem sum_order {α : Type*} (I : Finset α) (order cost : α → ℕ) (j : ℕ) :
    (∑ x∈I,order x) ≤ (∑ x∈I,(order x-j*cost x))+j*(∑ x∈I,cost x) := by
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

/-- Sum all of the chosen contacts for one word, including both pole blocks
and the unchosen code coordinates at which the row still has a root. -/
theorem certified (r : Schedule) (Q G : JetRow) (t : L) (S : L[X])
    (d W : ℕ) (height : MixedCubicWeight.height d Q<W)
    (nodes hits deep poles failed : Finset L)
    (hitSub : hits⊆nodes) (deepSub : deep⊆nodes) (apart : Disjoint poles nodes)
    (few : failed.card≤20) (mult codeCost poleCost : L→ℕ) (recv : L→L)
    (hitRows : ∀ x∈nodes, S.eval x=recv x → codeCost x≤3 ∧
      ∀ j, Site t S Q G x (if x∈deep then r.hit+r.extra else r.hit) (codeCost x) j)
    (onHits : ∀ x∈hits,S.eval x=recv x)
    (ordinary : ∀ x∈nodes,x∉deep → Site t S Q G x 1 0 0)
    (alternates : ∀ x∈deep,x∉failed → S.eval x≠recv x → ∀ j,Site t S Q G x r.alternate 2 j)
    (poleRows : ∀ x∈poles,∀ j,Site t S Q G x (mult x*r.pole) (poleCost x) j)
    (creditA : 3*d-1+(deep\hits).card+(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x) ≤
      MixedCubicWeight.height d G+2*hits.card+3*(∑ x∈poles,mult x))
    (creditB : 2*d-1+(deep\hits).card+(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x) ≤
      MixedCubicWeight.height d G+hits.card+4*(∑ x∈poles,mult x)+(hits∩deep).card)
    (fits : Fits r nodes.card hits.card deep.card d (∑ x∈poles,mult x) W) :
    MixedCubicLedger.Certified d r.l Q G t S := by
  let usedDeep := hits∩deep
  let unusedDeep := deep\hits
  let other := (nodes\hits)\deep
  let good := unusedDeep\failed
  have partDeep : usedDeep.card+unusedDeep.card=deep.card := by
    rw [show usedDeep=deep∩hits from inter_comm ..]
    exact card_inter_add_card_sdiff ..
  have deepRest : unusedDeep=(nodes\hits)∩deep := by
    ext x; simp only [unusedDeep,mem_sdiff,mem_inter]
    exact ⟨fun h=>⟨⟨deepSub h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  have partNodes : other.card+unusedDeep.card=nodes.card-hits.card := by
    rw [deepRest,add_comm,card_inter_add_card_sdiff,card_sdiff_of_subset hitSub]
  have enoughGood : unusedDeep.card ≤ good.card+20 := by
    have loss := le_card_sdiff failed unusedDeep
    dsimp only [good]
    omega
  have fs := fits.2 usedDeep.card (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right))
    (show deep.card-usedDeep.card≤nodes.card-hits.card by omega)
  have cardY : deep.card-usedDeep.card=unusedDeep.card := by omega
  rw [cardY] at fs
  let hp := hits∪poles
  have hitPole : Disjoint hits poles := apart.symm.mono_left hitSub
  have goodIn : good⊆nodes\hits := by
    intro x hx
    obtain ⟨hd,hn⟩:=mem_sdiff.mp (mem_sdiff.mp hx).1
    exact mem_sdiff.mpr ⟨deepSub hd,hn⟩
  have otherIn : other⊆nodes\hits := sdiff_subset
  have hpRest (R : Finset L) (sub : R⊆nodes\hits) : Disjoint hp R := by
    apply disjoint_union_left.mpr
    refine ⟨disjoint_left.mpr (fun x hh hr=>(mem_sdiff.mp (sub hr)).2 hh),apart.mono_right (sub.trans sdiff_subset)⟩
  let hitOrder (x : L) := if x∈deep then r.hit+r.extra else r.hit
  let hitPart (x : L) := if x∈hits then hitOrder x else mult x*r.pole
  let costPart (x : L) := if x∈hits then codeCost x else poleCost x
  have hitSum : (∑ x∈hits,hitOrder x)=r.hit*hits.card+r.extra*usedDeep.card := by
    have eq (x : L) : hitOrder x=r.hit+(if x∈deep then r.extra else 0) := by
      by_cases h : x∈deep <;> simp [hitOrder,h]
    simp only [eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_ite_mem,usedDeep]
    ac_rfl
  have hpOrder : (∑ x∈hp,hitPart x)=r.hit*hits.card+r.pole*(∑ x∈poles,mult x)+r.extra*usedDeep.card := by
    rw [sum_union hitPole, (sum_congr rfl (fun x hx=>ite_eq_left hx) :
      (∑ x∈hits,hitPart x)=∑ x∈hits,hitOrder x),hitSum]
    rw [show (∑ x∈poles,hitPart x)=(∑ x∈poles,mult x)*r.pole by
      rw [sum_mul]; exact sum_congr rfl (fun x hx=>ite_eq_right fun hh=>disjoint_left.mp hitPole hh hx)]
    rw [Nat.mul_comm _ r.pole,add_right_comm]
  have hpCost : (∑ x∈hp,costPart x)=(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x) := by
    rw [sum_union hitPole]
    exact congrArg₂ (·+·) (sum_congr rfl (fun x hx=>ite_eq_left hx))
      (sum_congr rfl (fun x hx=>ite_eq_right fun hh=>disjoint_left.mp hitPole hh hx))
  have hpRows (j : ℕ) (x : L) (hx : x∈hp) : Site t S Q G x (hitPart x) (costPart x) j := by
    by_cases inHit : x∈hits
    · simpa only [hitPart,costPart,ite_eq_left inHit,hitOrder] using (hitRows x (hitSub inHit) (onHits x inHit)).2 j
    · simpa only [hitPart,costPart,ite_eq_right inHit] using poleRows x ((mem_union.mp hx).resolve_left inHit) j
  let goodOrder (x : L) := if S.eval x=recv x then r.hit+r.extra else r.alternate
  let goodCost (x : L) := if S.eval x=recv x then codeCost x else 2
  have goodRows (j : ℕ) (x : L) (hx : x∈good) : Site t S Q G x (goodOrder x) (goodCost x) j := by
    have hd : x∈deep := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    by_cases agrees : S.eval x=recv x
    · simpa only [goodOrder,goodCost,ite_eq_left agrees,ite_eq_left hd] using (hitRows x (deepSub hd) agrees).2 j
    · simpa only [goodOrder,goodCost,ite_eq_right agrees] using alternates x hd (mem_sdiff.mp hx).2 agrees j
  have goodRate (j : ℕ) (hj : j≤r.l) (x : L) (hx : x∈good) :
      r.alternate-2*j ≤ goodOrder x-j*goodCost x := by
    by_cases agrees : S.eval x=recv x
    · have bound := (hitRows x (deepSub (mem_sdiff.mp (mem_sdiff.mp hx).1).1) agrees).1
      have mul := Nat.mul_le_mul_left j bound
      have fit := fits.1
      simp only [goodOrder,goodCost,ite_eq_left agrees]
      omega
    · simp only [goodOrder,goodCost,ite_eq_right agrees,mul_comm,le_refl]
  intro j hj
  by_cases zero : j=0
  · subst j
    have otherGood : Disjoint other good := disjoint_left.mpr (fun _ ho hg =>
      (mem_sdiff.mp ho).2 (mem_sdiff.mp (mem_sdiff.mp hg).1).1)
    have apartRest := hpRest (other∪good) (union_subset otherIn goodIn)
    let n (x : L) := if x∈hp then hitPart x else if x∈other then 1 else goodOrder x
    let b (x : L) := if x∈hp then costPart x else if x∈other then 0 else goodCost x
    refine ⟨hp∪(other∪good),n,b,?_,?_⟩
    · intro x hx
      by_cases hh : x∈hp
      · simpa only [n,b,ite_eq_left hh] using hpRows 0 x hh
      have hr := (mem_union.mp hx).resolve_left hh
      by_cases ho : x∈other
      · simpa only [n,b,ite_eq_right hh,ite_eq_left ho] using ordinary x (mem_sdiff.mp (otherIn ho)).1 (mem_sdiff.mp ho).2
      · simpa only [n,b,ite_eq_right hh,ite_eq_right ho] using goodRows 0 x ((mem_union.mp hr).resolve_left ho)
    · simp only [zero_mul,zero_add,Nat.sub_zero]
      rw [sum_union apartRest,sum_union otherGood]
      have hpEq : (∑ x∈hp,n x)=∑ x∈hp,hitPart x := sum_congr rfl (fun x hx=>ite_eq_left hx)
      have otherEq : (∑ x∈other,n x)=other.card := by
        calc
          _ = ∑ _x∈other,1 := sum_congr rfl (fun x hx=>by
            simp only [n,ite_eq_right (disjoint_left.mp apartRest · (mem_union_left good hx)),ite_eq_left hx])
          _ = _ := by simp
      have deepLower : r.alternate*good.card≤∑ x∈good,n x := by
        rw [mul_comm,←Nat.nsmul_eq_mul,←sum_const]
        apply sum_le_sum; intro x hx
        have noHp : x∉hp := fun h=>disjoint_left.mp apartRest h (mem_union_right other hx)
        have noOther : x∉other := fun h=>disjoint_left.mp otherGood h hx
        simpa only [n,ite_eq_right noHp,ite_eq_right noOther,zero_mul,mul_zero,Nat.sub_zero] using goodRate 0 (Nat.zero_le _) x hx
      rw [hpEq,hpOrder,otherEq]
      have loss := Nat.mul_le_mul_left r.alternate enoughGood
      rw [mul_add,Nat.mul_comm r.alternate 20] at loss
      have identity : r.alternate*unusedDeep.card=(r.alternate-1)*unusedDeep.card+unusedDeep.card := by
        rw [←Nat.succ_mul]; congr 1; have := r.alternatePos; omega
      rw [identity] at loss
      exact lt_of_lt_of_le height (by have h := fs.1; omega)
  · let n (x : L) := if x∈hp then hitPart x else goodOrder x
    let b (x : L) := if x∈hp then costPart x else goodCost x
    have sep := hpRest good goodIn
    refine ⟨hp∪good,n,b,?_,?_⟩
    · intro x hx
      by_cases hh : x∈hp
      · simpa only [n,b,ite_eq_left hh] using hpRows j x hh
      · simpa only [n,b,ite_eq_right hh] using goodRows j x ((mem_union.mp hx).resolve_left hh)
    · rw [sum_union sep]
      have ps : (∑ x∈hp,hitPart x) ≤ (∑ x∈hp,(n x-j*b x))+j*((∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x)) := by
        rw [←hpCost]; exact (sum_order hp hitPart costPart j).trans_eq
          (congrArg (·+j*(∑ x∈hp,costPart x)) (sum_congr rfl (fun x hx=>by simp only [n,b,ite_eq_left hx])))
      have gs : (r.alternate-2*j)*good.card ≤ ∑ x∈good,(n x-j*b x) := by
        rw [mul_comm,←Nat.nsmul_eq_mul,←sum_const]
        apply sum_le_sum; intro x hx
        have noHp : x∉hp := fun h=>disjoint_left.mp sep h hx
        simpa only [n,b,ite_eq_right noHp] using goodRate j hj x hx
      have loss := Nat.mul_le_mul_left (r.alternate-2*j) enoughGood
      have lossCap := Nat.mul_le_mul_left 20 (Nat.sub_le r.alternate (2*j))
      rw [mul_add,Nat.mul_comm _ 20] at loss
      rw [hpOrder] at ps
      have p : 0<j := Nat.pos_of_ne_zero zero
      rcases fs.2 j hj p with a|b'
      · have c := Nat.mul_le_mul_left j creditA
        rw [show 3*d-1+unusedDeep.card+(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x) =
          (3*d-1+unusedDeep.card)+((∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x)) by omega,
          show MixedCubicWeight.height d G+2*hits.card+3*(∑ x∈poles,mult x) =
          MixedCubicWeight.height d G+(2*hits.card+3*(∑ x∈poles,mult x)) by omega] at c
        simp only [Nat.mul_add] at c ps
        exact lt_of_lt_of_le height (by simp only [Nat.mul_add] at a; omega)
      · change 2*d-1+unusedDeep.card+_+_ ≤ MixedCubicWeight.height d G+hits.card+_+usedDeep.card at creditB
        have c := Nat.mul_le_mul_left j creditB
        rw [show 2*d-1+unusedDeep.card+(∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x) =
          (2*d-1+unusedDeep.card)+((∑ x∈hits,codeCost x)+(∑ x∈poles,poleCost x)) by omega,
          show MixedCubicWeight.height d G+hits.card+4*(∑ x∈poles,mult x)+usedDeep.card =
          MixedCubicWeight.height d G+(hits.card+4*(∑ x∈poles,mult x)+usedDeep.card) by omega] at c
        simp only [Nat.mul_add] at b' c ps
        exact lt_of_lt_of_le height (by omega)

#print axioms certified
end
end Research6977.MixedCubicStripSum

end Port_MixedCubicStripSum

section Port_MixedCubicWordCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

namespace Research6977.MixedCubicWordCount
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (JetRow law joint tags)
open MixedCubicMarkedRow (Schedule)
open MixedCubicMarkedPoles (Points)
open MixedCubicStripSum (Fits)
open MixedCubicLedger (Site)
open scoped Polynomial Classical BigOperators

private abbrev φ := algebraMap K L

private def code : I ↪ L := ⟨nodeL,φ.injective.comp node.injective⟩

private theorem point_root {h : ℕ} (D : PoleData h) (i : Fin 2) {x : L} (mem : x∈Points D i) :
    (D.block i).IsRoot x :=
  (mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp mem)

/-- Glue the contacts on the actual received coordinates and on the two
blocks. Both native degree credits use exactly the orders later stripped. -/
private theorem word_certificate {h : ℕ} {α : Type*} (D : PoleData h)
    (C H : Finset I) (subH : H⊆univ\C)
    (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (recv : I → L) (A B : Ordinate) (an : A≠0) (ir : Irreducible (law A B))
    (ay : A.natDegree=2) (by' : B.natDegree≤3)
    (deepOrders : ∀ i∈H,Polynomial.X^3 ∣
      MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law A B))
    (T : Finset α) (S : α → L[X]) (tag : α → L) (inj : Set.InjOn S (T:Set α))
    (d : ℕ) (dp : 0<d) (size : ∀ z∈T,(S z).natDegree≤d) (r : Schedule) (Q : JetRow) (W : ℕ)
    (height : MixedCubicWeight.height d Q<W)
    (fits : Fits r (univ\C).card (179720-C.card) H.card d (2*h) W)
    (sites : ∀ z∈T, let t := tag z
      ∃ hits ⊆ univ\C, hits.card=179720-C.card ∧ (∀ i∈hits,(S z).eval (nodeL i)=recv i) ∧
      (∀ i∉C,(S z).eval (nodeL i)=recv i → ∃ cost≤3,
        (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i)
          (Polynomial.C (Polynomial.C (recv i))) 1 (law A B)) ∧ (3≤cost → i∈H) ∧
        ∀ j,Site t (S z) Q (law A B) (nodeL i) (if i∈H then r.hit+r.extra else r.hit) cost j) ∧
      (∀ i∉C,i∉H → Site t (S z) Q (law A B) (nodeL i) 1 0 0) ∧
      (∃ fail : Finset H,fail.card≤20 ∧ ∀ i∉fail,(S z).eval (nodeL i)≠recv i → ∀ j,
        Site t (S z) Q (law A B) (nodeL i) r.alternate 2 j) ∧
      ∀ i (x:Points D i),let k := (D.block i).rootMultiplicity (x:L)
        ∃ cost≤3*k+1,(∃ b : (MixedCubicPole.Local t)[X],Polynomial.X^cost ∣
          MixedCubicChart.chart (MixedCubicPole.base t) (MixedCubicPole.parameter t) x b k (law A B)) ∧
          ∀ j,Site t (S z) Q (law A B) x (k*r.pole) cost j) :
    ∃ V⊆T, T.card≤V.card+1 ∧ ∀ z∈V,MixedCubicLedger.Certified d r.l Q (law A B) (tag z) (S z) := by
  obtain ⟨exc,subExc,one,credit⟩ := MixedCubicPoleCredit.word_credit T S inj A B an ir ay by' d dp size
  let E := (univ\C).map code
  let deep := H.map code
  let poles := Points D 0∪Points D 1
  let values := Function.extend nodeL recv (fun _=>0)
  have val (i : I) : values (nodeL i)=recv i := code.injective.extend_apply recv _ i
  have memDeep (i : I) : nodeL i∈deep ↔ i∈H := by
    change code i∈H.map code ↔ _
    exact mem_map' code
  have deepSub : deep⊆E := map_subset_map.mpr subH
  have poleSep : Disjoint poles E := by
    apply disjoint_left.mpr
    intro x pole atCode
    obtain ⟨i,_,rfl⟩ := mem_map.mp atCode
    rcases mem_union.mp pole with hx|hx
    · exact free 0 i (point_root D 0 hx)
    · exact free 1 i (point_root D 1 hx)
  let mult (x : L) := if x∈Points D 0 then (D.block 0).rootMultiplicity x else (D.block 1).rootMultiplicity x
  have multAt (i : Fin 2) {x : L} (hx : x∈Points D i) :
      mult x=(D.block i).rootMultiplicity x := by
    fin_cases i
    · exact ite_eq_left hx
    · exact ite_eq_right (fun hm=>disjoint_left.mp (MixedCubicMarkedPoles.apart D) hm hx)
  have multSum : (∑ x∈poles,mult x)=2*h := by
    rw [sum_union (MixedCubicMarkedPoles.apart D)]
    rw [sum_congr rfl (fun _ hx=>multAt 0 hx),sum_congr rfl (fun _ hx=>multAt 1 hx),
      MixedCubicMarkedPoles.multiplicities,MixedCubicMarkedPoles.multiplicities]
    omega
  refine ⟨T\exc,sdiff_subset,?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card subExc
    omega
  intro z hz
  obtain ⟨member,regular⟩ := mem_sdiff.mp hz
  let t := tag z
  obtain ⟨idx,idxSub,idxCount,hitIdx,codeRows,ordinaryRows,⟨fail,failCount,alternateRows⟩,poleRow⟩ := sites z member
  let hits := idx.map code
  let failed := fail.map (⟨fun i : H=>nodeL i,code.injective.comp Subtype.val_injective⟩ : H ↪ L)
  have onHits : ∀ x∈hits,(S z).eval x=values x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    simpa only [show code i=nodeL i from rfl,val] using hitIdx i hi
  have codeReceipt (x : L) : ∃ cost, x∈E → (S z).eval x=values x →
      cost≤3 ∧ (3≤cost → x∈deep) ∧
      (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) x
        (Polynomial.C (Polynomial.C ((S z).eval x))) 1 (law A B)) ∧
      ∀ j, Site t (S z) Q (law A B) x (if x∈deep then r.hit+r.extra else r.hit) cost j := by
    by_cases hx : x∈E ∧ (S z).eval x=values x
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx.1
      have agrees : (S z).eval (nodeL i)=recv i := by
        simpa only [show code i=nodeL i from rfl,val] using hx.2
      obtain ⟨cost,cap,cut,deepIf,rows⟩ := codeRows i (mem_sdiff.mp hi).2 agrees
      refine ⟨cost,fun _ _=>⟨cap,?_,?_,?_⟩⟩
      · exact fun hc=>(memDeep i).mpr (deepIf hc)
      · exact agrees.symm ▸ cut
      · simpa only [show code i=nodeL i from rfl,memDeep i] using rows
    · exact ⟨0,fun h₁ h₂=>(hx ⟨h₁,h₂⟩).elim⟩
  choose codeCost codePaid using codeReceipt
  have poleReceipt (x : L) : ∃ cost, x∈poles →
      (0<mult x ∧ ∃ (s : L) (b : (MixedCubicPole.Local s)[X]),Polynomial.X^cost ∣
        MixedCubicChart.chart (MixedCubicPole.base s) (MixedCubicPole.parameter s) x b (mult x) (law A B)) ∧
      ∀ j, Site t (S z) Q (law A B) x (mult x*r.pole) cost j := by
    by_cases hx : x∈poles
    · have applyBlock (i : Fin 2) (hi : x∈Points D i) : ∃ cost,
          (0<mult x ∧ ∃ (s : L) (b : (MixedCubicPole.Local s)[X]),Polynomial.X^cost ∣
            MixedCubicChart.chart (MixedCubicPole.base s) (MixedCubicPole.parameter s) x b (mult x) (law A B)) ∧
          ∀ j, Site t (S z) Q (law A B) x (mult x*r.pole) cost j := by
        rw [multAt i hi]
        obtain ⟨cost,_,⟨b,cut⟩,localRows⟩ := poleRow i ⟨x,hi⟩
        exact ⟨cost,⟨(rootMultiplicity_pos (D.monic i).ne_zero).mpr (point_root D i hi),t,b,cut⟩,localRows⟩
      obtain ⟨cost,good⟩ := (mem_union.mp hx).elim (applyBlock 0) (applyBlock 1)
      exact ⟨cost,fun _=>good⟩
    · exact ⟨0,fun hh=>(hx hh).elim⟩
  choose poleCost polePaid using poleReceipt
  have hitSub : hits⊆E := map_subset_map.mpr idxSub
  have costs := credit z member regular hits poles deep codeCost poleCost mult (poleSep.mono_right deepSub)
    (fun x hx=>by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact ⟨recv i,deepOrders i hi⟩)
    (fun x hx=>by
      obtain ⟨cap,places,div,_⟩ := codePaid x (hitSub hx) (onHits x hx)
      exact ⟨cap,places,fun two=>(pow_dvd_pow _ two).trans div⟩)
    (fun x hx=>(polePaid x hx).1)
  refine MixedCubicStripSum.certified r Q (law A B) t (S z) d W height E hits deep poles failed
    hitSub deepSub poleSep (by simpa only [failed,card_map] using failCount) mult codeCost poleCost values
    (fun x hx agree=>⟨(codePaid x hx agree).1,(codePaid x hx agree).2.2.2⟩) onHits
    ?_ ?_ (fun x hx=>(polePaid x hx).2) (by simpa only [Nat.add_assoc] using costs.1)
    (by simpa only [Nat.add_assoc] using costs.2) ?_
  · intro x hx ordinary
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ordinaryRows i (mem_sdiff.mp hi).2 (fun hm=>ordinary ((memDeep i).mpr hm))
  · intro x hx clean miss j
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have notFail : (⟨i,hi⟩ : H)∉fail := fun hf=>clean (mem_map.mpr ⟨⟨i,hi⟩,hf,rfl⟩)
    have misses : (S z).eval (nodeL i)≠recv i := fun hit=>miss (hit.trans (val i).symm)
    exact alternateRows ⟨i,hi⟩ notFail misses j
  · simpa only [E,hits,deep,card_map,idxCount,multSum] using fits

/-- The selected cubic has the stated word price as soon as the arithmetic
schedule supplies a common row for each possible family size. -/
theorem count {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2295≤M.overhead) (hi : M.overhead≤2328) (G : Jet) (gi : Irreducible G) (gs : G.natDegree=1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2)
    (D : PoleData M.overhead.toNat) (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    (budget : ℕ) (coversCompulsory : 17397674102538474+54001*(MixedCubicNative.tagWidth G)≤budget)
    (windows : Windows M.overhead.toNat (MixedCubicNative.tagWidth G) budget) :
    (MixedCubicNative.OnCubic M F G).card ≤ budget := by
  let h := M.overhead.toNat
  let v := MixedCubicNative.tagWidth G
  rcases MixedCubicMarkedRow.selected_row M F lo hi G gi gs src two D free res with paid|witnesses
  · exact paid.trans coversCompulsory
  obtain ⟨C,H,T,S,loc,off,recv,A,B,D,small,subH,subT,fees,_,inj,word,an,ay,by',az,bz,ir,on,free,deep,row⟩ := witnesses
  have codeCount : (univ\C).card=262144-C.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
  have deepCap : H.card≤262144-C.card := by rw [←codeCount]; exact card_le_card subH
  obtain ⟨r,W,width,wp,degreeLo,degreeHi,room,fits,price⟩ := windows C.card small H.card deepCap
  rw [←codeCount] at room fits
  obtain ⟨Q,live,slope,jointCap,tagCap,height,sites⟩ := row r W width wp room
  let d := 131071+h-C.card
  let tag (z : K) := φ (M.label z)
  obtain ⟨V,subV,one,cert⟩ := word_certificate D C H subH free recv A B an ir ay by' deep T S tag inj d (by dsimp [d]; omega)
    (fun z hz=>(word z hz).2) r Q W height fits sites
  have sub : V⊆Γ := subV.trans subT
  have words : RetainedShortening.Word 179720 133399 M.word F.scalar V :=
    ⟨F.distinct.mono sub,fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2328 hi (sub hz),
      fun z hz=>let m:=F.mark z (sub hz);⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have label : Function.Injective tag := φ.injective.comp (fun _ _ eq=>sub_left_inj.mp eq)
  have bill : V.card≤tariff r v := MixedCubicLedger.count words tag label A B an ir Q live d r.J r.l r.U v
    jointCap slope tagCap ay.le by' az bz degreeLo degreeHi loc off S (fun z hz=>(word z (subV hz)).1)
    (fun z hz=>(word z (subV hz)).2) (fun z hz=>on z (subV hz)) cert
  change (MixedCubicNative.OnCubic M F G).card≤T.card+(C.card+2)*v+H.card*v/21 at fees
  change tariff r v + 1 + (C.card+2)*v + H.card*v/21 ≤ budget at price
  omega

#print axioms count
end
end Research6977.MixedCubicWordCount

end Port_MixedCubicWordCount

namespace Checkpoint.CubicContact
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset K1 K1_14 K1_14_1
open Research6966 PadeNativeQuotient
open Research6977 MixedCubicNative MixedCubicWordCount
open K1_14_2_2_2_1 (seedDegree)
open scoped Classical

/-- Price the actual population of any native primitive cubic satisfying the
two measured seed caps, using the supplied arithmetic interpolation rows. -/
theorem count {top u del Γ} {M : P1.ModelAt top u del}
    (F : P1.FamilyAt 179720 M Γ) (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    {G : Pade.Row K1_14_3.SeedField} (N : Native G) (gp : G.primitive)
    (cubic : G.graphDegree = 3) (seed : seedDegree N.poly ≤ 226) (axisCap : axis N.poly 1 ≤ 20)
    (D : PoleData M.overhead.toNat) (free : ∀ i j, (D.block i).eval (nodeL j) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (budget : ℕ) (coversLinear : CubicLinearExit.price ≤ budget)
    (windows : Windows M.overhead.toNat (tagWidth N.poly) budget) :
    (OnCubic M F N.poly).card ≤ budget := by
  obtain ⟨src⟩ := integral_native N gp cubic seed
  by_cases low : src.A.natDegree ≤ 1
  · let T := OnCubic M F N.poly
    have subset : T ⊆ Γ := filter_subset ..
    have law (z : K) (hz : z ∈ T) :
        jetAt (Research6975.HighCommonFactor.native src.A src.B) (M.label z) (F.scalar z) = 0 := by
      unfold T OnCubic at hz
      exact MixedCubicNative.mark src (M.label z) (F.scalar z) (mem_filter.mp hz).2
    exact (CubicLinearExit.linear M F T subset (by omega) (by omega)
      src.A src.B src.A_seed src.B_seed low src.B_degree src.noVertical law).trans coversLinear
  have two : src.A.natDegree = 2 := by have := src.A_degree; omega
  have coversCompulsory : 17397674102538474+54001*(tagWidth N.poly) ≤ budget := by
    apply le_trans _ coversLinear
    change 17397674102538474+54001*(226+2130706433*axis N.poly 1)≤30648000000000552
    omega
  exact MixedCubicWordCount.count M F (by omega) (by omega) N.poly (NativeWitnessBank.irreducible N gp)
    (NativeGraphMarks.slope_degree N gp) src two D free res budget coversCompulsory windows

#print axioms count
end Checkpoint.CubicContact

end Merged_CP_CubicContactCount

-- merge9 module CP_CubicScheduleAffine
section Merged_CP_CubicScheduleAffine
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Research6977.MixedCubicAffineCheck

structure Box where
  cLo : ℕ
  cHi : ℕ
  dLo : ℕ
  dHi : ℕ

def Box.Covers (b : Box) (c D : ℕ) : Prop :=
  b.cLo≤c ∧ c≤b.cHi ∧ b.dLo≤D ∧ D≤b.dHi

/-- The two native credits exchange dominance on this plane. The height
coordinate is three times the physical height. -/
def Side (s : Option Bool) (h x : ℤ) : Prop :=
  match s with
  | none => True
  | some true => 48649≤h+x
  | some false => h+x≤48649

structure Affine where
  constant : ℤ
  height : ℤ
  shortened : ℤ
  hits : ℤ
  misses : ℤ

def Affine.eval (F : Affine) (h c x y : ℤ) : ℤ :=
  F.constant+F.height*h+F.shortened*c+F.hits*x+F.misses*y

def Affine.const (n : ℤ) : Affine := ⟨n,0,0,0,0⟩
def Affine.add (F G : Affine) : Affine :=
  ⟨F.constant+G.constant,F.height+G.height,F.shortened+G.shortened,F.hits+G.hits,F.misses+G.misses⟩
def Affine.scale (k : ℤ) (F : Affine) : Affine :=
  ⟨k*F.constant,k*F.height,k*F.shortened,k*F.hits,k*F.misses⟩

instance : Add Affine := ⟨Affine.add⟩
instance : HSMul ℤ Affine Affine := ⟨Affine.scale⟩
instance : Sub Affine := ⟨fun F G=>F+(-1:ℤ) • G⟩

@[simp] theorem Affine.eval_const (k h c x y : ℤ) : (Affine.const k).eval h c x y=k := by
  simp [Affine.const,Affine.eval]

@[simp] theorem Affine.eval_add (F G : Affine) (h c x y : ℤ) :
    (F+G).eval h c x y=F.eval h c x y+G.eval h c x y := by
  change (F.add G).eval h c x y=_
  simp only [Affine.eval,Affine.add]
  ring

@[simp] theorem Affine.eval_scale (k : ℤ) (F : Affine) (h c x y : ℤ) :
    (k • F).eval h c x y=k*F.eval h c x y := by
  change (F.scale k).eval h c x y=_
  simp only [Affine.eval,Affine.scale]
  ring

@[simp] theorem Affine.eval_sub (F G : Affine) (h c x y : ℤ) :
    (F-G).eval h c x y=F.eval h c x y-G.eval h c x y := by
  change (F+(-1:ℤ) • G).eval h c x y=_
  simp [sub_eq_add_neg]

private structure Span where
  lo : ℤ
  hi : ℤ

private def Span.Has (I : Span) (x : ℤ) : Prop := I.lo≤x ∧ x≤I.hi
private def Span.clipLo (I : Span) (a : ℤ) : Span := ⟨max I.lo a,I.hi⟩
private def Span.clipHi (I : Span) (b : ℤ) : Span := ⟨I.lo,min I.hi b⟩
private def Span.inter (I J : Span) : Span := ⟨max I.lo J.lo,min I.hi J.hi⟩

private theorem Span.memClipLo {I : Span} {x a : ℤ} (p : I.Has x) (q : a≤x) : (I.clipLo a).Has x :=
  ⟨max_le p.1 q,p.2⟩
private theorem Span.memClipHi {I : Span} {x a : ℤ} (p : I.Has x) (q : x≤a) : (I.clipHi a).Has x :=
  ⟨p.1,le_min p.2 q⟩
private theorem Span.memInter {I J : Span} {x : ℤ} (p : I.Has x) (q : J.Has x) : (I.inter J).Has x :=
  ⟨max_le p.1 q.1,le_min p.2 q.2⟩

private structure Piece where
  span : Span
  intercept : ℤ
  slope : ℤ

private def Piece.eval (l : Piece) (x : ℤ) : ℤ := l.intercept+l.slope*x
private def constant (I : Span) (v : ℤ) : List Piece := [⟨I,v,0⟩]
private def lower (I : Span) (a b : ℤ) : List Piece :=
  [⟨I.clipLo (b-a),a,0⟩,⟨I.clipHi (b-a),b,-1⟩]
private def upper (I : Span) (a b : ℤ) : List Piece :=
  [⟨I.clipHi (b-a),a,0⟩,⟨I.clipLo (b-a),b,-1⟩]

private theorem constant_correct {I : Span} {x : ℤ} (hx : I.Has x) (a : ℤ) :
    ∃ l∈constant I a,l.span.Has x ∧ l.eval x=a :=
  ⟨⟨I,a,0⟩,by simp [constant],hx,by simp [Piece.eval]⟩

private theorem lower_correct {I : Span} {x : ℤ} (hx : I.Has x) (a b : ℤ) :
    ∃ l∈lower I a b,l.span.Has x ∧ l.eval x=max a (b-x) := by
  by_cases h : b-a≤x
  · exact ⟨⟨I.clipLo (b-a),a,0⟩,by simp [lower],Span.memClipLo hx h,by simp [Piece.eval,max_eq_left (show b-x≤a by omega)]⟩
  · exact ⟨⟨I.clipHi (b-a),b,-1⟩,by simp [lower],Span.memClipHi hx (by omega),by
      rw [max_eq_right (show a≤b-x by omega)]
      simp [Piece.eval,sub_eq_add_neg]⟩

private theorem upper_correct {I : Span} {x : ℤ} (hx : I.Has x) (a b : ℤ) :
    ∃ l∈upper I a b,l.span.Has x ∧ l.eval x=min a (b-x) := by
  by_cases h : x≤b-a
  · exact ⟨⟨I.clipHi (b-a),a,0⟩,by simp [upper],Span.memClipHi hx h,by simp [Piece.eval,min_eq_left (show a≤b-x by omega)]⟩
  · exact ⟨⟨I.clipLo (b-a),b,-1⟩,by simp [upper],Span.memClipLo hx (by omega),by
      rw [min_eq_right (show b-x≤a by omega)]
      simp [Piece.eval,sub_eq_add_neg]⟩

private def xSpan (b : Box) (s : Option Bool) : Span :=
  let I : Span := ⟨max 0 ((b.dLo:ℤ)-82424),min b.dHi (179720-(b.cLo:ℤ))⟩
  match s with
  | none => I
  | some true => I.clipLo 41665
  | some false => I.clipHi 41764
private def heightPieces (I : Span) (s : Option Bool) (k : ℤ) : List Piece :=
  if 0≤k then
    if s=some true then lower I 6885 48649 else constant I 6885
  else
    if s=some false then upper I 6984 48649 else constant I 6984

private def shortenedPieces (b : Box) (I : Span) (k : ℤ) : List Piece :=
  if 0≤k then constant I b.cLo else upper I b.cHi 179720

private def missPieces (b : Box) (I : Span) (k : ℤ) : List Piece :=
  if 0≤k then lower I 0 b.dLo else upper I 82424 b.dHi

private def Piece.combine (F : Affine) (h c y : Piece) : Piece :=
  ⟨(h.span.inter c.span).inter y.span,
    F.constant+F.height*h.intercept+F.shortened*c.intercept+F.misses*y.intercept,
    F.hits+F.height*h.slope+F.shortened*c.slope+F.misses*y.slope⟩

private theorem Piece.combine_eval (F : Affine) (h c y : Piece) (x : ℤ) :
    (Piece.combine F h c y).eval x=F.eval (h.eval x) (c.eval x) x (y.eval x) := by
  simp only [Piece.combine,Piece.eval,Affine.eval]
  ring

private def Piece.check (l : Piece) : Bool :=
  if l.span.lo≤l.span.hi then decide (0<l.eval l.span.lo) && decide (0<l.eval l.span.hi) else true

private theorem Piece.positive {l : Piece} {x : ℤ} (checked : l.check=true) (hx : l.span.Has x) :
    0<l.eval x := by
  simp only [Piece.check,ite_eq_left (hx.1.trans hx.2),Bool.and_eq_true,decide_eq_true_eq] at checked
  by_cases hs : 0≤l.slope
  · exact checked.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hs) _)
  · exact checked.2.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hs)) _)

def check (b : Box) (s : Option Bool) (F : Affine) : Bool :=
  let I := xSpan b s
  (heightPieces I s F.height).all fun h =>
    (shortenedPieces b I F.shortened).all fun c =>
      (missPieces b I F.misses).all fun y => (Piece.combine F h c y).check

private theorem height_min {I : Span} {h x k : ℤ} (hx : I.Has x) (s : Option Bool)
    (lo : 6885≤h) (hi : h≤6984) (side : Side s h x) :
    ∃ l∈heightPieces I s k,l.span.Has x ∧ k*l.eval x≤k*h := by
  by_cases hk : 0≤k
  · by_cases positive : s=some true
    · subst s
      obtain ⟨l,mem,live,eq⟩ := lower_correct hx 6885 48649
      simp only [heightPieces,ite_eq_left hk]
      exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ max_le lo (show 48649-x≤h by
        have : 48649≤h+x:=side; omega)) hk⟩
    · obtain ⟨l,mem,live,eq⟩ := constant_correct hx 6885
      simp only [heightPieces,ite_eq_left hk,ite_eq_right positive]
      exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ lo) hk⟩
  · have neg := le_of_not_ge hk
    by_cases negative : s=some false
    · subst s
      obtain ⟨l,mem,live,eq⟩ := upper_correct hx 6984 48649
      simp only [heightPieces,ite_eq_right hk]
      exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min hi (show h≤48649-x by
        have : h+x≤48649:=side; omega)) neg⟩
    · obtain ⟨l,mem,live,eq⟩ := constant_correct hx 6984
      simp only [heightPieces,ite_eq_right hk,ite_eq_right negative]
      exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ hi) neg⟩

private theorem shortened_min (b : Box) {I : Span} {c x k : ℤ} (hx : I.Has x)
    (cl : (b.cLo:ℤ)≤c) (ch : c≤b.cHi) (xh : x+c≤179720) :
    ∃ l∈shortenedPieces b I k,l.span.Has x ∧ k*l.eval x≤k*c := by
  by_cases hk : 0≤k
  · obtain ⟨l,mem,live,eq⟩ := constant_correct hx b.cLo
    simp only [shortenedPieces,ite_eq_left hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ cl) hk⟩
  · obtain ⟨l,mem,live,eq⟩ := upper_correct hx b.cHi 179720
    simp only [shortenedPieces,ite_eq_right hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min ch (by omega)) (le_of_not_ge hk)⟩

private theorem miss_min (b : Box) {I : Span} {y x k : ℤ} (hx : I.Has x)
    (yl : 0≤y) (yh : y≤82424) (dl : (b.dLo:ℤ)≤x+y) (dh : x+y≤b.dHi) :
    ∃ l∈missPieces b I k,l.span.Has x ∧ k*l.eval x≤k*y := by
  by_cases hk : 0≤k
  · obtain ⟨l,mem,live,eq⟩ := lower_correct hx 0 b.dLo
    simp only [missPieces,ite_eq_left hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ max_le yl (by omega)) hk⟩
  · obtain ⟨l,mem,live,eq⟩ := upper_correct hx 82424 b.dHi
    simp only [missPieces,ite_eq_right hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min yh (by omega)) (le_of_not_ge hk)⟩

/-- On each clipped interval the lower envelope is linear, so its two
endpoint values certify the entire interval. -/
theorem positive (b : Box) (s : Option Bool) (F : Affine) (checked : check b s F=true)
    {h c x y : ℤ} (hl : 6885≤h) (hh : h≤6984) (cl : (b.cLo:ℤ)≤c) (ch : c≤b.cHi)
    (xl : 0≤x) (xh : x+c≤179720) (yl : 0≤y) (yh : y≤82424) (dl : (b.dLo:ℤ)≤x+y)
    (dh : x+y≤b.dHi) (side : Side s h x) : 0<F.eval h c x y := by
  have base : (⟨max 0 ((b.dLo:ℤ)-82424),min b.dHi (179720-(b.cLo:ℤ))⟩ : Span).Has x :=
    ⟨max_le xl (by omega),le_min (by omega) (by omega)⟩
  have hx : (xSpan b s).Has x := by
    rcases s with _|s
    · exact base
    cases s
    · exact Span.memClipHi base (by have : h+x≤48649:=side; omega)
    · exact Span.memClipLo base (by have : 48649≤h+x:=side; omega)
  obtain ⟨a,ha,ai,al⟩ := height_min hx s hl hh side (k:=F.height)
  obtain ⟨p,hp,pi,pl⟩ := shortened_min b hx cl ch xh (k:=F.shortened)
  obtain ⟨q,hq,qi,ql⟩ := miss_min b hx yl yh dl dh (k:=F.misses)
  simp only [check,List.all_eq_true] at checked
  have answer := Piece.positive (checked a ha p hp q hq) (Span.memInter (Span.memInter ai pi) qi)
  rw [Piece.combine_eval] at answer
  unfold Affine.eval at answer ⊢
  omega

#print axioms positive
end Research6977.MixedCubicAffineCheck

end Merged_CP_CubicScheduleAffine

-- merge9 module CP_CubicScheduleArithmetic
section Merged_CP_CubicScheduleArithmetic

set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

namespace Research6977.MixedCubicScheduleArithmetic
open Finset K1
open MixedCubicMarkedRow (Schedule poleRate)
open MixedCubicRationalSite (invoice)
open MixedCubicWordCount (tariff)
open MixedCubicAffineCheck (Affine Box Side)
open scoped BigOperators

structure Shape where
  J : ℕ
  l : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  g : ℕ

def Shape.drop (s : Shape) : ℕ := s.m+s.s-s.l-s.g+1
def Shape.e (s : Shape) : ℕ := s.J+2*s.l

def shape (i : Fin 18) : Shape :=
  match i.val with
  | 0 => ⟨45,9,32,47,5,5⟩
  | 1 => ⟨44,9,31,47,5,5⟩
  | 2 => ⟨38,7,26,41,4,5⟩
  | 3 => ⟨46,6,30,45,3,1⟩
  | 4 => ⟨38,5,24,39,4,4⟩
  | 5 => ⟨35,5,22,36,3,3⟩
  | 6 => ⟨57,3,35,55,3,1⟩
  | 7 => ⟨47,8,31,47,4,1⟩
  | 8 => ⟨48,5,30,48,5,4⟩
  | 9 => ⟨53,5,33,51,3,1⟩
  | 10 => ⟨53,5,33,52,4,1⟩
  | 11 => ⟨42,8,30,45,5,5⟩
  | 12 => ⟨56,3,33,53,10,10⟩
  | 13 => ⟨43,8,30,46,6,6⟩
  | 14 => ⟨40,8,29,44,4,4⟩
  | 15 => ⟨40,8,29,44,5,5⟩
  | 16 => ⟨41,8,29,44,6,6⟩
  | _ => ⟨42,8,30,45,6,6⟩

theorem legal (i : Fin 18) :
    let s := shape i
    0<s.l ∧ s.l≤s.J ∧ 3≤s.J-(s.m-s.l) ∧ 0<s.g ∧ s.drop≤s.J ∧ s.l≤s.J-s.drop ∧
      s.drop+s.g≤s.m+s.s-s.l+1 ∧ 0<s.r ∧ s.g+s.l≤s.m+s.s ∧ 3≤s.e ∧ s.e<64 := by
  fin_cases i <;> decide +kernel

def schedule (i : Fin 18) (U : ℕ) : Schedule :=
  let s := shape i
  have h := legal i
  ⟨s.J,s.l,U,s.m,s.s,s.g,s.r,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

structure LayerCount where
  terms : ℕ
  moment : ℕ
  deriving DecidableEq

def LayerCount.fee (l : LayerCount) (u U : ℕ) : ℕ := l.terms*(U+1)+u*l.moment

structure Metrics where
  slots : ℕ
  ordinate : ℕ
  slope : ℕ
  hit : ℕ
  deep : ℕ
  free : ℕ
  multiples : ℕ
  alternate : LayerCount
  simple : LayerCount
  repeated : LayerCount
  deriving DecidableEq

def slots (s : Shape) := ∑ q∈range (s.J+1), (min q s.l+1)
def ordinate (s : Shape) := ∑ q∈range (s.J+1), (min q s.l+1)*q
def slope (s : Shape) := ∑ q∈range (s.J+1),∑ j∈range (min q s.l+1), j
def layerCount (k r J l : ℕ) : LayerCount :=
  ⟨∑ q∈range (J+1),TraceLineArithmetic.layer l k r q,
    ∑ q∈range (J+1),TraceLineArithmetic.layer l k r q*(J+l-q)⟩
def fibreWidth (B l : ℕ) : ℕ := ∑ j∈range (l+1), (B+1-j)

def exactMetrics (s : Shape) : Metrics :=
  let F := s.J-(s.m-s.l)
  ⟨slots s,ordinate s,slope s,(layerCount 1 s.m s.J s.l).terms,
    (layerCount 1 (s.m+s.s) s.J s.l).terms,
    fibreWidth F s.l,fibreWidth (F-3) (s.l-1),
    layerCount 1 s.g (s.J-s.drop) s.l,layerCount 1 s.r s.J s.l,layerCount 2 s.r s.J s.l⟩

def metrics (i : Fin 18) : Metrics :=
  match i.val with
  | 0 => ⟨415,10230,1785,4125,5650,185,144,⟨98,2395⟩,⟨9325,333980⟩,⟨18564,667032⟩⟩
  | 1 => ⟨405,9780,1740,3850,5325,185,144,⟨98,2395⟩,⟨9289,324367⟩,⟨18515,648076⟩⟩
  | 2 => ⟨284,5872,952,2220,3020,132,98,⟨80,1714⟩,⟨5785,171046⟩,⟨11545,341895⟩⟩
  | 3 => ⟨308,7532,896,2716,3325,140,105,⟨7,154⟩,⟨6378,224968⟩,⟨12696,449446⟩⟩
  | 4 => ⟨219,4426,530,1495,2071,105,75,⟨41,807⟩,⟨4128,118471⟩,⟨8235,236816⟩⟩
  | 5 => ⟨201,3760,485,1243,1630,99,70,⟨26,493⟩,⟨3489,93166⟩,⟨6957,186206⟩⟩
  | 6 => ⟨226,6608,334,2324,2750,98,66,⟨4,94⟩,⟨5844,239424⟩,⟨11674,478778⟩⟩
  | 7 => ⟨396,10068,1524,3552,4614,189,148,⟨9,216⟩,⟨8614,318558⟩,⟨17128,636086⟩⟩
  | 8 => ⟨279,7036,680,2395,3310,129,95,⟨41,930⟩,⟨6378,227368⟩,⟨12726,454544⟩⟩
  | 9 => ⟨309,8566,755,2926,3511,141,105,⟨6,147⟩,⟨7243,286842⟩,⟨14441,573349⟩⟩
  | 10 => ⟨309,8566,755,2926,3718,141,105,⟨6,141⟩,⟨7536,296084⟩,⟨15034,591906⟩⟩
  | 11 => ⟨351,8043,1344,3309,4614,153,116,⟨89,1952⟩,⟨7774,255794⟩,⟨15506,511204⟩⟩
  | 12 => ⟨222,6380,328,2060,3540,102,69,⟨174,4146⟩,⟨5420,220240⟩,⟨10826,440396⟩⟩
  | 13 => ⟨360,8430,1380,3309,4902,162,124,⟨122,2764⟩,⟨8152,273620⟩,⟨16262,546856⟩⟩
  | 14 => ⟨333,7296,1272,3075,4065,144,108,⟨59,1251⟩,⟨7369,231103⟩,⟨14712,461976⟩⟩
  | 15 => ⟨333,7296,1272,3075,4334,144,108,⟨89,1863⟩,⟨7369,231103⟩,⟨14712,461976⟩⟩
  | 16 => ⟨342,7665,1308,3075,4613,153,116,⟨122,2642⟩,⟨7405,238760⟩,⟨14768,477136⟩⟩
  | _ => ⟨351,8043,1344,3309,4901,153,116,⟨122,2642⟩,⟨7774,255794⟩,⟨15506,511204⟩⟩

theorem metrics_eq (i : Fin 18) : metrics i=exactMetrics (shape i) := by
  fin_cases i <;> decide +kernel

private theorem invoice_eq (u k r J l U : ℕ) :
    invoice u k r J l U=(layerCount k r J l).fee u U := by
  let A (q : ℕ) := TraceLineArithmetic.layer l k r q
  let I := range (J+1)
  change (∑ q∈I,(U+u*(J+l-q)+1)*A q)=(∑ q∈I,A q)*(U+1)+u*(∑ q∈I,A q*(J+l-q))
  calc
    _ = ∑ q∈I,(A q*(U+1)+u*(A q*(J+l-q))) := by
      apply sum_congr rfl
      intro q _
      ring
    _ = _ := by rw [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]

def Metrics.ordinary (M : Metrics) (U v : ℕ) :=
  M.hit*(U+1)+(M.free*(U+1)-M.multiples*(U-v+1))
def Metrics.deepFee (M : Metrics) (U v : ℕ) := M.deep*(U+1)+M.alternate.fee v U
def Metrics.poles (M : Metrics) (U : ℕ) :=
  max (2*M.simple.fee 1 U) (M.repeated.fee 1 U)+max (2*M.simple.fee p U) (M.repeated.fee p U)

theorem ordinary_eq (i : Fin 18) (U v : ℕ) :
    (schedule i U).ordinaryFee v=(metrics i).ordinary U v := by
  rw [metrics_eq]
  unfold Metrics.ordinary exactMetrics Schedule.ordinaryFee MixedCubicFibre.count fibreWidth
  rw [invoice_eq]
  simp [LayerCount.fee,schedule]

theorem deep_eq (i : Fin 18) (U v : ℕ) : (schedule i U).deepFee v=(metrics i).deepFee U v := by
  rw [metrics_eq]
  unfold Metrics.deepFee exactMetrics Schedule.deepFee
  rw [invoice_eq,invoice_eq]
  simp [LayerCount.fee,schedule,Schedule.drop,Shape.drop]

theorem poles_eq (i : Fin 18) (U : ℕ) :
    poleRate 1 (schedule i U).pole (schedule i U).J (schedule i U).l U+
      poleRate p (schedule i U).pole (schedule i U).J (schedule i U).l U=(metrics i).poles U := by
  rw [metrics_eq]
  simp only [poleRate,invoice_eq,Metrics.poles,exactMetrics,schedule]

theorem metrics_pos (i : Fin 18) : 0<(metrics i).slots ∧ (metrics i).slope≤(metrics i).ordinate := by
  fin_cases i <;> decide +kernel

private def hh : Affine := ⟨0,1,0,0,0⟩
private def cc : Affine := ⟨0,0,1,0,0⟩
private def xx : Affine := ⟨0,0,0,1,0⟩
private def yy : Affine := ⟨0,0,0,0,1⟩

private def heightBound (s : Shape) (j : ℕ) (first : Bool) : Affine :=
  let a := Affine.const 539160-(3:ℤ) • cc
  let d := Affine.const 393213+hh-(3:ℤ) • cc
  let P := (2:ℤ) • hh
  let base := (s.m:ℤ) • a+(s.r:ℤ) • P+(3*(s.s:ℤ)) • xx
  let y := (3:ℤ) • yy
  let bonus := if j=0 then Affine.const 247272+((s.g-1:ℕ):ℤ) • y
    else
      let credit := if first then (3:ℤ) • d-Affine.const 3-(2:ℤ) • a-(3:ℤ) • P+y
        else (2:ℤ) • d-Affine.const 3-a-(4:ℤ) • P+y-(3:ℤ) • xx
      (j:ℤ) • credit+((s.g-2*j:ℕ):ℤ) • y
  base+bonus-Affine.const (60*(s.g:ℤ))

def surplus (i : Fin 18) (U v j : ℕ) (first : Bool) : Affine :=
  let M := metrics i
  let n := Affine.const 786432-(3:ℤ) • cc
  let d := Affine.const 393213+hh-(3:ℤ) • cc
  let D := (3:ℤ) • (xx+yy)
  (2:ℤ) • (((U:ℤ)+1) • ((M.slots:ℤ) • heightBound (shape i) j first-
      (M.ordinate:ℤ) • d+Affine.const (3*(M.slope:ℤ)))-
    (M.ordinary U v:ℤ) • (n-D)-(M.deepFee U v:ℤ) • D)-
    (M.poles U:ℤ) • hh

def check (b : Box) (i : Fin 18) (U v : ℕ) : Bool :=
  MixedCubicAffineCheck.check b none (surplus i U v 0 true) &&
    (List.range (shape i).l).all (fun k=>
      MixedCubicAffineCheck.check b (some true) (surplus i U v (k+1) true) &&
      MixedCubicAffineCheck.check b (some false) (surplus i U v (k+1) false))

def allowance (s : Shape) (a d P x y : ℕ) (j : ℕ) (first : Bool) : ℤ :=
  let base := (s.m:ℤ)*a+s.r*P+s.s*x
  let bonus := if j=0 then 82424+((s.g-1:ℕ):ℤ)*y
    else
      let credit := if first then 3*(d:ℤ)-1-2*a-3*P+y else 2*(d:ℤ)-1-a-4*P+y-x
      j*credit+((s.g-2*j:ℕ):ℤ)*y
  base+bonus-20*s.g

private theorem eval_surplus (i : Fin 18) (U v j h c x y : ℕ) (first : Bool)
    (hc : c<54000) (hd : x+y≤262144-c) :
    let M := metrics i
    let a := 179720-c
    let d := 131071+h-c
    let W := allowance (shape i) a d (2*h) x y j first
    (surplus i U v j first).eval (3*(h:ℤ)) c x y =
      3*(2*(((U:ℤ)+1)*((M.slots:ℤ)*W-(M.ordinate:ℤ)*d+(M.slope:ℤ))-
        (262144-c-(x+y):ℕ)*(M.ordinary U v:ℤ)-(x+y:ℕ)*(M.deepFee U v:ℤ))-
        h*(M.poles U:ℤ)) := by
  have ca : (c:ℤ)≤179720 := by omega
  have cd : (c:ℤ)≤131071+h := by omega
  have cn : (c:ℤ)≤262144 := by omega
  have cD : (x:ℤ)+y≤262144-c := by omega
  by_cases zero : j=0
  · simp only [surplus,heightBound,allowance,ite_eq_left zero]
    simp only [Affine.eval_scale,Affine.eval_sub,Affine.eval_add,Affine.eval_const]
    simp only [hh,cc,xx,yy,Affine.eval,zero_mul,one_mul,zero_add,add_zero]
    push_cast [Nat.cast_sub (show c≤179720 by omega), Nat.cast_sub (show c≤131071+h by omega),
      Nat.cast_sub (show c≤262144 by omega), Nat.cast_sub hd]
    ring
  · cases first <;> simp only [surplus,heightBound,allowance,ite_eq_right zero,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      simp only [Affine.eval_scale,Affine.eval_sub,Affine.eval_add,Affine.eval_const]
      simp only [hh,cc,xx,yy,Affine.eval,zero_mul,one_mul,zero_add,add_zero]
      push_cast [Nat.cast_sub (show c≤179720 by omega), Nat.cast_sub (show c≤131071+h by omega),
        Nat.cast_sub (show c≤262144 by omega), Nat.cast_sub hd]
      ring

theorem surplus_pos (b : Box) (i : Fin 18) (U v j h c x y : ℕ) (first : Bool)
    (checked : check b i U v=true) (part : b.Covers c (x+y)) (lo : 2295≤h) (hi : h≤2328)
    (hc : c<54000) (hd : x+y≤262144-c) (hit : x≤179720-c) (miss : y≤82424)
    (hj : j≤(shape i).l) (side : j=0 ∨ Side (some first) (3*(h:ℤ)) x) :
    let M := metrics i
    let a := 179720-c
    let d := 131071+h-c
    let W := allowance (shape i) a d (2*h) x y j first
    0<2*(((U:ℤ)+1)*((M.slots:ℤ)*W-(M.ordinate:ℤ)*d+(M.slope:ℤ))-
       (262144-c-(x+y):ℕ)*(M.ordinary U v:ℤ)-(x+y:ℕ)*(M.deepFee U v:ℤ))-h*(M.poles U:ℤ) := by
  simp only [Box.Covers] at part
  have region (s : Option Bool) (any : MixedCubicAffineCheck.check b s (surplus i U v j first)=true)
      (p : Side s (3*(h:ℤ)) x) : 0<(surplus i U v j first).eval (3*(h:ℤ)) c x y :=
    MixedCubicAffineCheck.positive b s _ any (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p
  have positive : 0<(surplus i U v j first).eval (3*(h:ℤ)) c x y := by
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at checked
    by_cases zero : j=0
    · subst j
      cases first
      · exact region none (by simpa [surplus,heightBound] using checked.1) trivial
      · exact region none checked.1 trivial
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      have verified := checked.2 k (by omega)
      cases first
      · exact region (some false) verified.2 (side.resolve_left (by omega))
      · exact region (some true) verified.1 (side.resolve_left (by omega))
  rw [eval_surplus i U v j h c x y first hc hd] at positive
  omega

#print axioms surplus_pos
end Research6977.MixedCubicScheduleArithmetic

end Merged_CP_CubicScheduleArithmetic

-- merge9 module CP_CubicScheduleCover
section Merged_CP_CubicScheduleCover
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace Research6977.MixedCubicScheduleCover
open Finset K1 MixedCubicScheduleArithmetic
open MixedCubicAffineCheck (Box Side)
open MixedCubicMarkedRow (Schedule poleRate)
open MixedCubicWordCount (Windows tariff)
open scoped BigOperators

def budget (k : ℕ) : ℕ := if k≤16 then 37000000000000000 else 45000000000000000
def width (k : ℕ) : ℕ := 226+p*k

private theorem signed_source_le (i : Fin 18) (U W d : ℕ) :
    ((U:ℤ)+1)*(((metrics i).slots:ℤ)*W-((metrics i).ordinate:ℤ)*d+((metrics i).slope:ℤ)) ≤
      ↑(∑ q∈range ((shape i).J+1),∑ j∈range (min q (shape i).l+1),(U+1)*(W+j-d*q)) := by
  rw [metrics_eq]
  let s := shape i
  let I := range (s.J+1)
  let J (q : ℕ) := range (min q s.l+1)
  have count (q : ℕ) : ((J q).card:ℤ)=((min q s.l:ℕ):ℤ)+1 := by simp [J]
  let A (q : ℕ) : ℤ := ((min q s.l:ℕ):ℤ)+1
  have exactCount :
      (∑ q∈I,∑ j∈J q,((U:ℤ)+1)*((W:ℤ)+j-d*q)) =
      ((U:ℤ)+1)*((∑ q∈I,A q)*W-(∑ q∈I,A q*q)*d+(∑ q∈I,∑ j∈J q,(j:ℤ))) := by
    have inner (q : ℕ) : (∑ j∈J q,((W:ℤ)+j-d*q)) = A q*W-(A q*q)*d+∑ j∈J q,(j:ℤ) := by
      rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,count]
      dsimp only [A]
      ring
    simp only [←mul_sum,inner,sum_add_distrib,sum_sub_distrib,←sum_mul]
  unfold exactMetrics slots ordinate MixedCubicScheduleArithmetic.slope
  change ((U:ℤ)+1)*((↑(∑ q∈I,(min q s.l+1)):ℤ)*W-
    (↑(∑ q∈I,(min q s.l+1)*q):ℤ)*d+↑(∑ q∈I,∑ j∈J q,j)) ≤ _
  push_cast
  simp only [A,Nat.cast_min] at exactCount
  rw [←exactCount]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : ((d*q:ℕ):ℤ)=(d:ℤ)*q := Nat.cast_mul ..
  omega

private def invoice (M : Metrics) (U v h n deep : ℕ) : ℕ :=
  2*((n-deep)*M.ordinary U v+deep*M.deepFee U v)+h*M.poles U

private theorem height_exists (i : Fin 18) (U v h c D : ℕ)
    (cFit : c<54000)
    (positive : ∀ x≤min (179720-c) D,D-x≤82424 →
      ∀ j≤(shape i).l, ∀ first : Bool, (j=0 ∨ Side (some first) (3*(h:ℤ)) x) →
      let a := 179720-c
      let d := 131071+h-c
      let M := metrics i
      0<2*(((U:ℤ)+1)*((M.slots:ℤ)*allowance (shape i) a d (2*h) x (D-x) j first-M.ordinate*d+M.slope)-
          (262144-c-D:ℕ)*(M.ordinary U v:ℤ)-D*(M.deepFee U v:ℤ))-
          h*(M.poles U:ℤ)) :
    ∃ W, 0<W ∧ (schedule i U).Room h (262144-c) D v (131071+h-c) W ∧
      MixedCubicStripSum.Fits (schedule i U) (262144-c) (179720-c) D (131071+h-c) (2*h) W := by
  let M := metrics i
  let s := shape i
  let a := 179720-c
  let d := 131071+h-c
  let n := 262144-c
  let cash := invoice M U v h n D
  let step := 2*(U+1)*M.slots
  let due := cash+2*(U+1)*(M.ordinate*d-M.slope)
  let W := due/step+1
  have shift : M.slope≤M.ordinate*d := (metrics_pos i).2.trans (Nat.le_mul_of_pos_right _ (by dsimp [d];omega))
  have stepPos : 0<step := Nat.mul_pos (by positivity) (metrics_pos i).1
  have dueW : due<step*W := by
    rw [Nat.mul_comm step W,←Nat.div_lt_iff_lt_mul stepPos]
    exact Nat.lt_succ_self _
  have dueLower : due/step*step≤due := Nat.div_mul_le_self _ _
  have spend (V : ℤ) :
      2*(((U:ℤ)+1)*((M.slots:ℤ)*V-(M.ordinate:ℤ)*d+M.slope))-(cash:ℤ) =
        (step:ℤ)*V-(due:ℤ) := by
    dsimp only [step,due]
    push_cast [Nat.cast_sub shift]
    ring
  refine ⟨W,Nat.succ_pos _,?_,?_⟩
  · unfold Schedule.Room
    rw [ordinary_eq,deep_eq]
    change 2*((n-D)*M.ordinary U v+D*M.deepFee U v)+h*
      (poleRate 1 (schedule i U).pole (schedule i U).J (schedule i U).l U+
       poleRate p (schedule i U).pole (schedule i U).J (schedule i U).l U) < _
    rw [poles_eq]
    have bound := signed_source_le i U W d
    have nat : (due:ℤ)<(step:ℤ)*W := by exact_mod_cast dueW
    have excess : (cash:ℤ)<2*(((U:ℤ)+1)*((M.slots:ℤ)*W-M.ordinate*d+M.slope)) := by
      exact sub_pos.mp ((spend W).symm ▸ sub_pos.mpr nat)
    have twice := mul_le_mul_of_nonneg_left bound (by decide : (0:ℤ)≤2)
    change cash < _
    exact_mod_cast excess.trans_le twice
  · have bound (x : ℕ) (hx : x≤min a D) (hy : D-x≤82424)
        (j : ℕ) (hj : j≤s.l) (first : Bool) (side : j=0 ∨ Side (some first) (3*(h:ℤ)) x) :
        (W:ℤ)≤allowance s a d (2*h) x (D-x) j first := by
      let V := allowance s a d (2*h) x (D-x) j first
      have room := positive x hx hy j hj first side
      have eq := spend V
      have bill : (cash:ℤ)=2*((n-D:ℕ)*(M.ordinary U v:ℤ)+D*(M.deepFee U v:ℤ))+h*(M.poles U:ℤ) := by
        dsimp only [cash,invoice]
        push_cast
        rfl
      rw [bill] at eq
      have clear : (due:ℤ)<(step:ℤ)*V := by
        change 0<2*(((U:ℤ)+1)*((M.slots:ℤ)*V-M.ordinate*d+M.slope)-
          (n-D:ℕ)*(M.ordinary U v:ℤ)-D*(M.deepFee U v:ℤ))-h*(M.poles U:ℤ) at room
        omega
      let K := due/step
      have lo : (K:ℤ)*(step:ℤ)≤(due:ℤ) := by
        rw [←Nat.cast_mul]
        exact Int.ofNat_le.mpr dueLower
      by_contra! small
      have wVal : (W:ℤ)=(K:ℤ)+1 := by
        change ((K+1:ℕ):ℤ)=(K:ℤ)+1
        simp only [Nat.cast_add,Nat.cast_one]
      rw [wVal] at small
      have up : V≤(K:ℤ) := by omega
      have z := mul_le_mul_of_nonneg_left up (show 0≤(step:ℤ) by positivity)
      exact clear.not_ge (z.trans (by rw [mul_comm]; exact lo))
    have aFit : a≤n := by dsimp [a,n]; omega
    have margin : n-a=82424 := by dsimp [a,n]; omega
    have da : 1≤2*d := by dsimp [d];omega
    have da' : 1≤3*d := by dsimp [d];omega
    refine ⟨(legal i).2.2.2.2.2.2.2.2.1,?_⟩
    intro x hx hy
    change x≤min a D at hx
    change D-x≤n-a at hy
    rw [margin] at hy
    let y := D-x
    have zero := bound x hx hy 0 (Nat.zero_le _) true (Or.inl rfl)
    change (W:ℤ) ≤ _ at zero
    dsimp only [allowance] at zero
    simp only [ite_true] at zero
    have zeroTest : W+20*s.g≤s.m*a+s.r*(2*h)+s.s*x+82424+(s.g-1)*y := by
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+ (82424+((s.g-1:ℕ):ℤ)*y)-20*s.g at zero
      exact_mod_cast (show (W:ℤ)+20*s.g≤(s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+82424+((s.g-1:ℕ):ℤ)*y by
        omega)
    refine ⟨?_,?_⟩
    · change W+20*s.g≤s.m*a+s.r*(2*h)+s.s*x+(n-a)+(s.g-1)*y
      rwa [margin]
    intro j hj jpos
    have hj' : j≤s.l := hj
    have nonzero : j≠0 := by omega
    by_cases first : 48649≤3*(h:ℤ)+x
    · left
      have pass := bound x hx hy j hj' true (Or.inr first)
      simp only [allowance,ite_eq_right nonzero,ite_true] at pass
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+
        ((j:ℤ)*(3*(d:ℤ)-1-2*a-3*(2*h:ℕ)+y)+((s.g-2*j:ℕ):ℤ)*y)-20*s.g at pass
      change W+20*s.g+j*(2*a+3*(2*h)) ≤ s.m*a+s.r*(2*h)+s.s*x+j*(3*d-1+y)+(s.g-2*j)*y
      zify [da']
      push_cast at pass
      nlinarith only [pass]
    · right
      have pass := bound x hx hy j hj' false (Or.inr (show 3*(h:ℤ)+x≤48649 by omega))
      simp only [allowance,ite_eq_right nonzero,Bool.false_eq_true,ite_false] at pass
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+
        ((j:ℤ)*(2*(d:ℤ)-1-a-4*(2*h:ℕ)+y-x)+((s.g-2*j:ℕ):ℤ)*y)-20*s.g at pass
      change W+20*s.g+j*(a+4*(2*h)+x) ≤ s.m*a+s.r*(2*h)+s.s*x+j*(2*d-1+y)+(s.g-2*j)*y
      zify [da]
      push_cast at pass
      nlinarith only [pass]

private def guardCap (b : Box) : ℕ := b.cHi+ (min b.dHi (262144-b.cLo)+20)/21+3

def checkRow (b : Box) (k fee : ℕ) (i : Fin 18) (U : ℕ) : Bool :=
  decide (width k≤U ∧ tariff (schedule i U) (width k)+guardCap b*width k+1≤fee) &&
    MixedCubicScheduleArithmetic.check b i U (width k)

private theorem row_valid (h k fee c D : ℕ) (b : Box) (i : Fin 18) (U : ℕ)
    (lo : 2295≤h) (hi : h≤2328) (cFit : c<54000) (dFit : D≤262144-c) (box : b.Covers c D)
    (verified : checkRow b k fee i U=true) :
    ∃ (r : MixedCubicMarkedRow.Schedule) (W : ℕ), width k≤r.U ∧ 0<W ∧ 3≤r.J+2*r.l ∧ r.J+2*r.l<64 ∧
      r.Room h (262144-c) D (width k) (131071+h-c) W ∧
      MixedCubicStripSum.Fits r (262144-c) (179720-c) D (131071+h-c) (2*h) W ∧
      tariff r (width k)+1+(c+2)*width k+D*width k/21≤fee := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at verified
  let v := width k
  obtain ⟨W,pos,room,fits⟩ := height_exists i U v h c D cFit (by
    intro x hx hy j hj first side
    have xD := (le_min_iff.mp hx).2
    have total : x+(D-x)=D := Nat.add_sub_of_le xD
    have ok := surplus_pos b i U v j h c x (D-x) first verified.2 (total.symm ▸ box)
      lo hi cFit (total.symm ▸ dFit) (le_min_iff.mp hx).1 hy hj side
    simpa only [total] using ok)
  obtain ⟨fw,paid⟩ := verified.1
  change tariff (schedule i U) v+guardCap b*v+1≤fee at paid
  have shape := legal i
  refine ⟨schedule i U,W,fw,pos,shape.2.2.2.2.2.2.2.2.2.1,shape.2.2.2.2.2.2.2.2.2.2,room,fits,?_⟩
  let guards := (min b.dHi (262144-b.cLo)+20)/21
  have dh : D≤min b.dHi (262144-b.cLo) := le_min box.2.2.2 (dFit.trans (Nat.sub_le_sub_left box.1 _))
  have pay : D*v/21≤guards*v := by
    have cap : min b.dHi (262144-b.cLo)≤21*guards := by dsimp [guards];omega
    have spend := Nat.mul_le_mul_right v (dh.trans cap)
    have rewrite : 21*guards*v=(guards*v)*21 := by ac_rfl
    rw [rewrite] at spend
    exact (Nat.div_le_div_right spend).trans_eq (Nat.mul_div_cancel _ (by decide))
  have sh := Nat.mul_le_mul_right v (show c+2≤b.cHi+3 by have hh := box.2.1; omega)
  have expand : guardCap b*v=(b.cHi+3)*v+guards*v := by
    rw [←Nat.add_mul]
    congr 1
    dsimp [guardCap,guards]
    omega
  change tariff (schedule i U) v+1+(c+2)*v+D*v/21≤fee
  omega

inductive Plan where
  | row (i : Fin 18) (U : ℕ)
  | empty
  | splitShortened (mid : ℕ) (left right : Plan)
  | splitDeep (mid : ℕ) (left right : Plan)

def Plan.checkAt (k fee : ℕ) (b : Box) : Plan → Bool
  | .row i U => checkRow b k fee i U
  | .empty => decide (262144<b.cLo+b.dLo)
  | .splitShortened mid left right =>
    left.checkAt k fee {b with cHi:=min b.cHi mid} && right.checkAt k fee {b with cLo:=max b.cLo (mid+1)}
  | .splitDeep mid left right =>
    left.checkAt k fee {b with dHi:=min b.dHi mid} && right.checkAt k fee {b with dLo:=max b.dLo (mid+1)}

private theorem Plan.locate (plan : Plan) (k fee : ℕ) (b : Box) (h c D : ℕ)
    (lo : 2295≤h) (hi : h≤2328) (cFit : c<54000) (dFit : D≤262144-c)
    (inBox : b.Covers c D) (verified : plan.checkAt k fee b=true) :
    ∃ (r : MixedCubicMarkedRow.Schedule) (W : ℕ), width k≤r.U ∧ 0<W ∧ 3≤r.J+2*r.l ∧ r.J+2*r.l<64 ∧
      r.Room h (262144-c) D (width k) (131071+h-c) W ∧
      MixedCubicStripSum.Fits r (262144-c) (179720-c) D (131071+h-c) (2*h) W ∧
      tariff r (width k)+1+(c+2)*width k+D*width k/21≤fee := by
  induction plan generalizing b with
  | row i U => exact row_valid h k fee c D b i U lo hi cFit dFit inBox verified
  | empty =>
    simp only [Plan.checkAt,decide_eq_true_eq] at verified
    have ⟨a,_,d,_⟩ := inBox
    omega
  | splitShortened mid left right useLeft useRight =>
    obtain ⟨a,boundC,d,boundD⟩ := inBox
    simp only [Plan.checkAt,Bool.and_eq_true] at verified
    by_cases left : c≤mid
    · exact useLeft {b with cHi:=min b.cHi mid} ⟨a,le_min boundC left,d,boundD⟩ verified.1
    · exact useRight {b with cLo:=max b.cLo (mid+1)} ⟨max_le a (by omega),boundC,d,boundD⟩ verified.2
  | splitDeep mid left right useLeft useRight =>
    obtain ⟨a,boundC,d,boundD⟩ := inBox
    simp only [Plan.checkAt,Bool.and_eq_true] at verified
    by_cases left : D≤mid
    · exact useLeft {b with dHi:=min b.dHi mid} ⟨a,boundC,d,le_min boundD left⟩ verified.1
    · exact useRight {b with dLo:=max b.dLo (mid+1)} ⟨a,boundC,max_le d (by omega),boundD⟩ verified.2

def full : Box := ⟨0,53999,0,262144⟩

theorem windowsAt (k fee : ℕ) (plan : Plan) (valid : plan.checkAt k fee full=true) (h : ℕ)
    (lo : 2295≤h) (hi : h≤2328) : Windows h (width k) fee := by
  intro c hc D hd
  exact plan.locate k fee full h c D lo hi hc hd (by simp [full,Box.Covers];omega) valid

def Plan.check (k : ℕ) (b : Box) (plan : Plan) : Bool := plan.checkAt k (budget k) b

theorem windows (k : ℕ) (plan : Plan) (valid : plan.check k full=true) (h : ℕ)
    (lo : 2295≤h) (hi : h≤2328) : Windows h (width k) (budget k) :=
  windowsAt k (budget k) plan valid h lo hi

#print axioms windows
end Research6977.MixedCubicScheduleCover

end Merged_CP_CubicScheduleCover

-- merge9 module CP_CubicScheduleTable00
section Merged_CP_CubicScheduleTable00
set_option Elab.async false

-- Generated by CubicScheduleGenerate.py.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace Research6977.MixedCubicScheduleTable
open MixedCubicScheduleCover

private def plan0 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 1041432107659)
        (.splitDeep 32768
          (.row 3 1229317560855)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 1041432107621)
                (.splitDeep 40960
                  (.row 3 1229317560953)
                  (.splitShortened 37124
                    (.row 3 1229317560976)
                    (.row 8 1229317561176))))
              (.row 4 1797163394544))
            (.splitDeep 49152
              (.row 8 1229317561075)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1797163394511)
                    (.row 8 1229317561123))
                  (.row 4 1797163394470))
                (.row 8 1229317561069))))))
      (.splitShortened 26999
        (.row 2 1530443413064)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 1041432107563)
            (.row 4 1797163394378))
          (.row 5 2045781265395))))
    (.row 2 1530443412753)

theorem width0 : ∃ plan : Plan, plan.check 0 full = true :=
  ⟨plan0, by decide +kernel⟩

private def plan1 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 1020449195217)
        (.splitDeep 32768
          (.row 3 1212599890084)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 1020091158774)
                (.splitDeep 40960
                  (.row 3 1213527977143)
                  (.splitShortened 37124
                    (.row 3 1213739292160)
                    (.row 8 1215631074805))))
              (.row 4 1781995203027))
            (.splitDeep 49152
              (.row 8 1214675378749)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1781686277470)
                    (.row 8 1215125617780))
                  (.row 4 1781296627646))
                (.row 8 1214620160754))))))
      (.splitShortened 26999
        (.row 2 1512598570421)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 1019545947835)
            (.row 4 1780436500240))
          (.row 5 2028030405001))))
    (.row 2 1509668848765)

theorem width1 : ∃ plan : Plan, plan.check 1 full = true :=
  ⟨plan1, by decide +kernel⟩

private def plan2 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 999466282775)
        (.splitDeep 32768
          (.row 3 1195882219313)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 998750209926)
                (.splitDeep 40960
                  (.row 3 1197738393333)
                  (.splitShortened 37124
                    (.row 3 1198161023344)
                    (.row 8 1201944588433))))
              (.row 4 1766827011511))
            (.splitDeep 49152
              (.row 8 1200033196422)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1766209160429)
                    (.row 8 1200933674436))
                  (.row 4 1765429860823))
                (.splitDeep 57344
                  (.row 8 1199977978431)
                  (.row 9 1013273414723)))))))
      (.splitShortened 26999
        (.row 2 1494753727778)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 997659788106)
            (.row 4 1763709606101))
          (.row 5 2010279544607))))
    (.row 2 1488894284777)

theorem width2 : ∃ plan : Plan, plan.check 2 full = true :=
  ⟨plan2, by decide +kernel⟩

private def plan3 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 978483370332)
        (.splitDeep 32768
          (.row 3 1179164548543)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 977409261079)
                (.splitDeep 40960
                  (.row 3 1181948809522)
                  (.splitShortened 37124
                    (.row 3 1182582754528)
                    (.row 8 1188258102062))))
              (.row 4 1751658819994))
            (.splitDeep 49152
              (.row 8 1185391014096)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1750732043388)
                    (.row 8 1186741731093))
                  (.row 4 1749563093999))
                (.splitDeep 57344
                  (.row 8 1185308187111)
                  (.row 9 999194067888)))))))
      (.splitShortened 26999
        (.row 2 1476908885136)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 975773628378)
            (.splitDeep 81920
              (.row 4 1747225195222)
              (.row 5 1993080033680)))
          (.row 5 1992528684213))))
    (.row 2 1468119720789)

theorem width3 : ∃ plan : Plan, plan.check 3 full = true :=
  ⟨plan3, by decide +kernel⟩

private def plan4 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 957500457890)
        (.splitDeep 32768
          (.row 3 1162446877772)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 956068312231)
                (.splitDeep 40960
                  (.row 3 1166159225712)
                  (.splitShortened 37124
                    (.row 3 1167004485712)
                    (.row 8 1174571615690))))
              (.row 4 1736490628478))
            (.splitDeep 49152
              (.row 8 1170748831770)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1735254926346)
                    (.row 8 1172549787750))
                  (.row 4 1733696327175))
                (.splitDeep 57344
                  (.row 8 1170638395790)
                  (.row 9 985114721054)))))))
      (.splitShortened 26999
        (.row 2 1459064042493)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 953887468649)
            (.splitDeep 81920
              (.row 4 1730579128834)
              (.row 5 1975512956435)))
          (.row 5 1974777823819))))
    (.row 2 1447345156801)

theorem width4 : ∃ plan : Plan, plan.check 4 full = true :=
  ⟨plan4, by decide +kernel⟩

end Research6977.MixedCubicScheduleTable

end Merged_CP_CubicScheduleTable00

-- merge9 module CP_CubicScheduleTable05
section Merged_CP_CubicScheduleTable05
set_option Elab.async false

-- Generated by CubicScheduleGenerate.py.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace Research6977.MixedCubicScheduleTable
open MixedCubicScheduleCover

private def plan5 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 936517545448)
        (.splitDeep 32768
          (.row 3 1145729207001)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 934727363384)
                (.splitDeep 40960
                  (.row 3 1150369641902)
                  (.splitShortened 37124
                    (.row 3 1151426216896)
                    (.row 8 1160885129319))))
              (.row 4 1721322436962))
            (.splitDeep 49152
              (.row 8 1156106649444)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1719777809305)
                    (.row 8 1158357844407))
                  (.row 4 1717829560352))
                (.splitDeep 57344
                  (.row 8 1155968604469)
                  (.row 9 971035374219)))))))
      (.splitShortened 26999
        (.row 2 1441219199850)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 1 965521184486)
            (.splitDeep 81920
              (.row 4 1713933062445)
              (.row 5 1957945879190)))
          (.row 5 1957026963425))))
    (.row 2 1426570592813)

theorem width5 : ∃ plan : Plan, plan.check 5 full = true :=
  ⟨plan5, by decide +kernel⟩

private def plan6 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 915534633006)
        (.splitDeep 32768
          (.row 3 1129011536230)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 913386414536)
                (.splitDeep 40960
                  (.row 3 1134580058091)
                  (.splitShortened 37124
                    (.row 3 1135847948081)
                    (.row 8 1147198642947))))
              (.row 4 1706154245445))
            (.splitDeep 49152
              (.row 8 1141464467117)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1704300692264)
                    (.row 8 1144165901064))
                  (.row 4 1701962793528))
                (.splitDeep 57344
                  (.row 8 1141298813149)
                  (.row 9 956956027385)))))))
      (.splitShortened 26999
        (.row 2 1423374357208)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 1 943546656518)
            (.splitDeep 81920
              (.row 4 1697286996057)
              (.row 5 1940378801946)))
          (.row 5 1939276103031))))
    (.row 2 1405796028825)

theorem width6 : ∃ plan : Plan, plan.check 6 full = true :=
  ⟨plan6, by decide +kernel⟩

private def plan7 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 894551720564)
        (.splitDeep 32768
          (.row 4 1682336139106)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 892045465689)
                (.splitDeep 40960
                  (.row 3 1118790474281)
                  (.splitShortened 37124
                    (.row 4 1693996137353)
                    (.splitDeep 45056
                      (.row 7 904208568282)
                      (.row 3 1118597211319)))))
              (.row 4 1690986053929))
            (.splitDeep 49152
              (.row 8 1126822284791)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1688823575223)
                    (.row 8 1129973957721))
                  (.row 4 1686096026705))
                (.splitDeep 57344
                  (.row 8 1126629021828)
                  (.row 9 942876680551)))))))
      (.splitShortened 26999
        (.row 2 1405529514565)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1933944742558)
            (.splitDeep 81920
              (.row 4 1680640929669)
              (.row 5 1922811724701)))
          (.row 5 1921525242637))))
    (.row 2 1385021464837)

theorem width7 : ∃ plan : Plan, plan.check 7 full = true :=
  ⟨plan7, by decide +kernel⟩

private def plan8 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 873568808121)
        (.splitDeep 32768
          (.row 4 1665932245491)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 870704516842)
                (.splitDeep 40960
                  (.row 3 1103000890471)
                  (.splitShortened 37124
                    (.row 4 1679257957748)
                    (.splitDeep 45056
                      (.row 7 884605205493)
                      (.row 3 1102780018514)))))
              (.row 4 1675817862412))
            (.splitDeep 49152
              (.row 8 1112180102465)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1673346458182)
                    (.row 8 1115782014377))
                  (.row 4 1670229259881))
                (.splitDeep 57344
                  (.row 8 1111959230508)
                  (.row 9 928797333716)))))))
      (.splitShortened 26999
        (.row 2 1387684671923)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1917968096412)
            (.splitDeep 81920
              (.row 4 1663994863280)
              (.splitShortened 47249
                (.row 5 1911606371934)
                (.row 4 1663348241269))))
          (.row 5 1903774382243))))
    (.row 2 1364246900849)

theorem width8 : ∃ plan : Plan, plan.check 8 full = true :=
  ⟨plan8, by decide +kernel⟩

private def plan9 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 852585895679)
        (.splitDeep 32768
          (.row 4 1649528351876)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 849363567994)
                (.splitDeep 40960
                  (.row 3 1087211306661)
                  (.splitShortened 37124
                    (.row 4 1664519778143)
                    (.splitDeep 45056
                      (.row 7 865001842704)
                      (.row 3 1086962825709)))))
              (.row 4 1660649670896))
            (.splitDeep 49152
              (.row 8 1097537920138)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 920498745593)
                      (.row 3 1084564028835))
                    (.row 8 1101590071034))
                  (.row 4 1654362493058))
                (.splitDeep 57344
                  (.row 8 1097289439187)
                  (.row 9 914717986882)))))))
      (.splitShortened 26999
        (.row 2 1369839829280)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1901991450265)
            (.splitDeep 81920
              (.row 4 1647348796892)
              (.splitShortened 47249
                (.row 5 1894834510238)
                (.row 4 1646621347130))))
          (.row 5 1886023521849))))
    (.row 2 1343472336861)

theorem width9 : ∃ plan : Plan, plan.check 9 full = true :=
  ⟨plan9, by decide +kernel⟩

end Research6977.MixedCubicScheduleTable

end Merged_CP_CubicScheduleTable05

-- merge9 module CP_CubicScheduleTable10
section Merged_CP_CubicScheduleTable10
set_option Elab.async false

-- Generated by CubicScheduleGenerate.py.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace Research6977.MixedCubicScheduleTable
open MixedCubicScheduleCover

private def plan10 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 831602983237)
        (.splitDeep 32768
          (.row 4 1633124458261)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 828022619147)
                (.splitDeep 40960
                  (.row 3 1071421722850)
                  (.splitShortened 37124
                    (.row 4 1649781598538)
                    (.splitDeep 45056
                      (.row 7 845398479915)
                      (.row 3 1071145632905)))))
              (.row 4 1645481479380))
            (.splitDeep 49152
              (.row 8 1082895737812)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 907061705275)
                      (.row 3 1068480303047))
                    (.row 9 904920683533))
                  (.row 4 1638495726234))
                (.splitDeep 57344
                  (.row 8 1082619647867)
                  (.row 9 900638640048)))))))
      (.splitShortened 26999
        (.row 2 1351994986637)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1886014804119)
            (.splitDeep 81920
              (.row 4 1630702730504)
              (.splitShortened 47249
                (.row 5 1878062648542)
                (.row 4 1629894452991))))
          (.row 5 1868272661455))))
    (.row 2 1322697772873)

theorem width10 : ∃ plan : Plan, plan.check 10 full = true :=
  ⟨plan10, by decide +kernel⟩

private def plan11 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 810620070795)
        (.splitDeep 32768
          (.row 4 1616720564645)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 806681670299)
                (.splitDeep 40960
                  (.row 3 1055632139040)
                  (.splitShortened 37124
                    (.row 4 1635043418933)
                    (.splitDeep 45056
                      (.row 8 1078918060559)
                      (.row 3 1055328440100)))))
              (.row 4 1630313287863))
            (.splitDeep 49152
              (.row 8 1068253555486)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 893624664957)
                      (.row 3 1052396577260))
                    (.row 9 891269541042))
                  (.row 4 1622628959411))
                (.splitDeep 57344
                  (.row 8 1067949856546)
                  (.row 9 886559293213)))))))
      (.splitShortened 26999
        (.row 2 1334150143995)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1870038157972)
            (.splitDeep 81920
              (.row 4 1614056664115)
              (.splitShortened 47249
                (.row 5 1861290786847)
                (.row 4 1613167558853))))
          (.row 5 1850521801061))))
    (.row 2 1301923208885)

theorem width11 : ∃ plan : Plan, plan.check 11 full = true :=
  ⟨plan11, by decide +kernel⟩

private def plan12 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 789637158353)
        (.splitDeep 32768
          (.row 4 1600316671030)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 785340721452)
                (.splitDeep 40960
                  (.row 3 1039842555230)
                  (.splitShortened 37124
                    (.row 4 1620305239328)
                    (.splitDeep 45056
                      (.row 8 1065245378685)
                      (.row 3 1039511247296)))))
              (.row 4 1615145096347))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1059345548939)
                (.splitDeep 40960
                  (.row 8 1053942681093)
                  (.splitShortened 50624
                    (.row 8 1056478461049)
                    (.row 6 924178244738))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1037911624630)
                        (.row 8 1062046982861))
                      (.row 3 1036312851472))
                    (.row 9 877618398552))
                  (.row 4 1606762192587))
                (.splitDeep 57344
                  (.row 8 1053280065226)
                  (.row 9 872479946379)))))))
      (.splitShortened 26999
        (.row 2 1316305301352)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1854061511826)
            (.splitDeep 81920
              (.row 4 1597410597727)
              (.splitShortened 47249
                (.row 5 1844518925151)
                (.row 4 1596440664714))))
          (.row 5 1832770940667))))
    (.row 2 1281148644897)

theorem width12 : ∃ plan : Plan, plan.check 12 full = true :=
  ⟨plan12, by decide +kernel⟩

private def plan13 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 768654245911)
        (.splitDeep 32768
          (.row 4 1583912777415)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 763999772605)
                (.splitDeep 40960
                  (.row 3 1024052971419)
                  (.splitShortened 37124
                    (.row 4 1605567059722)
                    (.splitDeep 45056
                      (.row 8 1051572696810)
                      (.row 3 1023694054491)))))
              (.row 4 1599976904830))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1045181214590)
                (.splitDeep 40960
                  (.row 8 1039328107761)
                  (.splitShortened 50624
                    (.row 8 1042075202712)
                    (.row 6 914407089395))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1021961129938)
                        (.row 8 1048107768004))
                      (.row 3 1020229125685))
                    (.row 9 863967256061))
                  (.row 4 1590895425764))
                (.splitDeep 57344
                  (.row 8 1038610273905)
                  (.row 9 858400599545)))))))
      (.splitShortened 26999
        (.row 2 1298460458709)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1838084865679)
            (.splitDeep 81920
              (.row 4 1580764531339)
              (.splitShortened 47249
                (.row 5 1827747063455)
                (.row 4 1579713770575))))
          (.row 5 1815020080273))))
    (.row 2 1260374080909)

theorem width13 : ∃ plan : Plan, plan.check 13 full = true :=
  ⟨plan13, by decide +kernel⟩

private def plan14 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 747671333468)
        (.splitDeep 32768
          (.row 4 1567508883800)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 742658823757)
                (.splitDeep 40960
                  (.row 8 1038093277897)
                  (.splitShortened 37124
                    (.row 4 1590828880117)
                    (.splitDeep 45056
                      (.row 8 1037900014936)
                      (.splitShortened 38812
                        (.row 3 1009548834074)
                        (.splitDeep 47104
                          (.row 8 1037802887909)
                          (.row 3 1007876861687)))))))
              (.row 4 1584808713314))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1031016880241)
                (.splitDeep 40960
                  (.row 8 1024713534429)
                  (.splitShortened 50624
                    (.row 8 1027671944374)
                    (.row 6 904635934053))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1006010635246)
                        (.row 9 853313544001))
                      (.row 3 1004145399897))
                    (.row 9 850316113571))
                  (.row 4 1575028658940))
                (.splitDeep 57344
                  (.row 8 1023940482585)
                  (.row 9 844321252710)))))))
      (.splitShortened 26999
        (.row 2 1280615616067)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1822108219533)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1573898519324)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1569573561945)
                    (.row 9 843993802327))
                  (.row 4 1564118464950)))
              (.splitShortened 47249
                (.row 5 1810975201760)
                (.row 4 1562986876437))))
          (.row 5 1797269219879))))
    (.row 2 1239599516921)

theorem width14 : ∃ plan : Plan, plan.check 14 full = true :=
  ⟨plan14, by decide +kernel⟩

end Research6977.MixedCubicScheduleTable

end Merged_CP_CubicScheduleTable10

-- merge9 module CP_CubicScheduleTable15
section Merged_CP_CubicScheduleTable15
set_option Elab.async false

-- Generated by CubicScheduleGenerate.py.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace Research6977.MixedCubicScheduleTable
open MixedCubicScheduleCover

private def plan15 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 726688421026)
        (.splitDeep 32768
          (.row 4 1551104990185)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 721317874910)
                (.splitDeep 40960
                  (.row 8 1024434400520)
                  (.splitShortened 37124
                    (.row 4 1576090700512)
                    (.splitDeep 45056
                      (.row 8 1024227333061)
                      (.splitShortened 38812
                        (.row 3 993851067868)
                        (.splitDeep 47104
                          (.row 8 1024123268390)
                          (.row 3 992059668882)))))))
              (.row 4 1569640521798))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1016852545892)
                (.splitDeep 40960
                  (.row 8 1010098961097)
                  (.splitShortened 50624
                    (.row 8 1013268686036)
                    (.row 6 894864778710))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 4 1567928236088)
                        (.row 9 839876503683))
                      (.row 4 1565006638894))
                    (.splitDeep 53248
                      (.row 8 1016645478434)
                      (.row 9 836664971081)))
                  (.row 4 1559161892117))
                (.splitDeep 57344
                  (.row 8 1009270691264)
                  (.row 9 830241905876)))))))
      (.splitShortened 26999
        (.row 2 1262770773424)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1806131573386)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1557951028243)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1553317145339)
                    (.row 9 829891066180))
                  (.row 4 1547472398562)))
              (.splitShortened 47249
                (.row 5 1794203340064)
                (.row 4 1546259982298))))
          (.row 5 1779518359485))))
    (.row 2 1218824952933)

theorem width15 : ∃ plan : Plan, plan.check 15 full = true :=
  ⟨plan15, by decide +kernel⟩

private def plan16 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.splitDeep 32768
          (.row 0 707202424620)
          (.splitShortened 13499
            (.splitDeep 49152
              (.row 1 752874007361)
              (.splitShortened 6749
                (.splitDeep 57344
                  (.row 1 759175835183)
                  (.row 2 1277882079276))
                (.row 0 718659589663)))
            (.row 0 705705508584)))
        (.splitDeep 32768
          (.row 4 1534701096569)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 699976926062)
                (.splitDeep 40960
                  (.splitShortened 37124
                    (.row 3 980507003833)
                    (.row 7 727965417686))
                  (.splitShortened 37124
                    (.row 4 1561352520907)
                    (.splitDeep 45056
                      (.row 8 1010554651187)
                      (.splitShortened 38812
                        (.row 3 978153301661)
                        (.splitDeep 47104
                          (.row 8 1010443648871)
                          (.row 3 976242476077)))))))
              (.row 4 1554472330281))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1002688211543)
                (.splitDeep 40960
                  (.row 8 995484387765)
                  (.splitShortened 50624
                    (.row 8 998865427699)
                    (.splitDeep 45056
                      (.splitShortened 52312
                        (.row 10 818716911918)
                        (.row 6 885280737872))
                      (.row 8 995042643854)))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 4 1552645892192)
                        (.row 9 826439463365))
                      (.row 4 1549529521853))
                    (.splitDeep 53248
                      (.row 8 1002467339588)
                      (.row 9 823013828590)))
                  (.row 4 1543295125293))
                (.splitDeep 57344
                  (.row 8 994600899944)
                  (.row 9 816162559042)))))))
      (.splitShortened 26999
        (.row 2 1244925930782)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1790154927240)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1542003537161)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1537060728733)
                    (.row 9 815788330033))
                  (.row 4 1530826332174)))
              (.splitShortened 47249
                (.row 5 1777431478369)
                (.row 4 1529533088159))))
          (.row 5 1761767499091))))
    (.row 2 1198050388945)

theorem width16 : ∃ plan : Plan, plan.check 16 full = true :=
  ⟨plan16, by decide +kernel⟩

private def plan17 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 909897106387)
        (.splitDeep 32768
          (.row 4 1906873072393)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 903810487460)
                (.splitDeep 40960
                  (.row 3 1226693028098)
                  (.splitShortened 37124
                    (.row 4 1935190210740)
                    (.splitDeep 45056
                      (.row 8 1262680361232)
                      (.row 3 1226223675193)))))
              (.row 4 1927880008203))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1254322269114)
                (.splitDeep 40960
                  (.row 8 1246668206353)
                  (.splitShortened 50624
                    (.row 8 1250260561281)
                    (.row 6 1100496978271))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 1038176933292)
                      (.row 3 1221692614455))
                    (.row 9 1034537196345))
                  (.row 4 1916004227908))
                (.splitDeep 57344
                  (.row 8 1245729500543)
                  (.row 9 1027257722453)))))))
      (.splitShortened 26999
        (.row 2 1557987772454)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2216509365911)
            (.splitDeep 81920
              (.row 4 1902756135224)
              (.splitShortened 47249
                (.row 5 2202990701490)
                (.row 4 1901382063459))))
          (.row 5 2186347723514))))
    (.row 2 1508182509272)

theorem width17 : ∃ plan : Plan, plan.check 17 full = true :=
  ⟨plan17, by decide +kernel⟩

private def plan18 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 888914193945)
        (.splitDeep 32768
          (.row 4 1890469178777)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 882469538613)
                (.splitDeep 40960
                  (.row 3 1210903444287)
                  (.splitShortened 37124
                    (.row 4 1920452031135)
                    (.splitDeep 45056
                      (.row 8 1249007679358)
                      (.row 3 1210406482388)))))
              (.row 4 1912711816687))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1240157934765)
                (.splitDeep 40960
                  (.row 8 1232053633021)
                  (.splitShortened 50624
                    (.row 8 1235857302943)
                    (.row 6 1090725822928))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1208007048397)
                        (.row 9 1024739892973))
                      (.row 3 1205608888667))
                    (.row 9 1020886053855))
                  (.row 4 1900137461085))
                (.splitDeep 57344
                  (.row 8 1231059709222)
                  (.row 9 1013178375619)))))))
      (.splitShortened 26999
        (.row 2 1540142929811)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2200532719764)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1898684424437)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1893123764960)
                    (.row 9 1012757367984))
                  (.row 4 1886110068835)))
              (.splitShortened 47249
                (.row 5 2186218839794)
                (.row 4 1884655169321))))
          (.row 5 2168596863120))))
    (.row 2 1487407945284)

theorem width18 : ∃ plan : Plan, plan.check 18 full = true :=
  ⟨plan18, by decide +kernel⟩

private def plan19 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 867931281503)
        (.splitDeep 32768
          (.row 4 1874065285162)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 861128589766)
                (.splitDeep 40960
                  (.row 8 1235597282930)
                  (.splitShortened 37124
                    (.row 4 1905713851530)
                    (.splitDeep 45056
                      (.row 8 1235334997483)
                      (.row 3 1194589289584)))))
              (.row 4 1897543625170))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1225993600416)
                (.splitDeep 40960
                  (.row 8 1217439059689)
                  (.splitShortened 50624
                    (.row 8 1221454044606)
                    (.row 6 1080954667586))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1192056553705)
                        (.row 9 1011302852655))
                      (.row 3 1189525162880))
                    (.row 9 1007234911365))
                  (.row 4 1884270694261))
                (.splitDeep 57344
                  (.row 8 1216389917902)
                  (.row 9 999099028784)))))))
      (.splitShortened 26999
        (.row 2 1522298087169)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2184556073618)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1882736933356)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1876867348354)
                    (.row 9 998654631837))
                  (.row 4 1869464002447)))
              (.splitShortened 47249
                (.row 5 2169446978099)
                (.row 4 1867928275182))))
          (.row 5 2150846002726))))
    (.row 2 1466633381296)

theorem width19 : ∃ plan : Plan, plan.check 19 full = true :=
  ⟨plan19, by decide +kernel⟩

end Research6977.MixedCubicScheduleTable

end Merged_CP_CubicScheduleTable15

-- merge9 module CP_CubicScheduleTable20
section Merged_CP_CubicScheduleTable20
set_option Elab.async false

-- Generated by CubicScheduleGenerate.py.
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace Research6977.MixedCubicScheduleTable
open MixedCubicScheduleCover

private def plan20 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.splitDeep 32768
          (.row 0 848819514103)
          (.splitShortened 13499
            (.splitDeep 49152
              (.row 0 864076542909)
              (.splitShortened 6749
                (.splitDeep 57344
                  (.row 1 912638921981)
                  (.row 2 1545648430090))
                (.row 0 863140970388)))
            (.row 0 846948369061)))
        (.splitDeep 32768
          (.row 4 1857661391547)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 839787640918)
                (.splitDeep 40960
                  (.splitShortened 37124
                    (.row 3 1184102756466)
                    (.row 7 874773255401))
                  (.splitShortened 37124
                    (.row 4 1890975671925)
                    (.splitDeep 45056
                      (.row 8 1221662315609)
                      (.splitShortened 38812
                        (.row 3 1181160628756)
                        (.splitDeep 47104
                          (.row 8 1221523562714)
                          (.row 3 1178772096779)))))))
              (.row 4 1882375433654))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1211829266067)
                (.splitDeep 40960
                  (.row 8 1202824486357)
                  (.splitShortened 50624
                    (.row 8 1207050786268)
                    (.row 6 1071183512243))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1176106059013)
                        (.row 9 997865812336))
                      (.row 3 1173441437092))
                    (.row 9 993583768874))
                  (.row 4 1868403927438))
                (.splitDeep 57344
                  (.row 8 1201720126581)
                  (.row 9 985019681950)))))))
      (.splitShortened 26999
        (.row 2 1504453244526)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 2168579427471)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1866789442275)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1860610931748)
                    (.row 9 984551895689))
                  (.row 4 1852817936059)))
              (.splitShortened 47249
                (.row 5 2152675116403)
                (.row 4 1851201381043))))
          (.row 5 2133095142332))))
    (.row 2 1445858817308)

theorem width20 : ∃ plan : Plan, plan.check 20 full = true :=
  ⟨plan20, by decide +kernel⟩

end Research6977.MixedCubicScheduleTable

end Merged_CP_CubicScheduleTable20

-- merge9 module CP_CubicPrice
section Merged_CP_CubicPrice

set_option Elab.async false
set_option autoImplicit false

namespace Checkpoint.CubicPrice
open Finset Polynomial
open K1 (K I)
open K1_14 (jetAt)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_14_3 (SeedField)
open Research6966
open Research6977
open MixedCubicScheduleCover
open MixedCubicScheduleTable

private theorem verified (k : Fin 21) : ∃ plan : Plan, plan.check k.val full=true := by
  fin_cases k <;> first
    | exact width0
    | exact width1
    | exact width2
    | exact width3
    | exact width4
    | exact width5
    | exact width6
    | exact width7
    | exact width8
    | exact width9
    | exact width10
    | exact width11
    | exact width12
    | exact width13
    | exact width14
    | exact width15
    | exact width16
    | exact width17
    | exact width18
    | exact width19
    | exact width20

/-- The numerical windows and both earlier exits bound the whole native
cubic population at the same agreement and height as the packet. -/
theorem count {u : P1.Words} {del : Finset I} {M : LightPacketGeometry.Model u del} {Γ : Finset K}
    (F : LightPacketGeometry.Family M Γ) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (cubic : G.graphDegree=3) (seed : K1_14_2_2_2_1.seedDegree N.poly≤226)
    (small : PadeNativeQuotient.axis N.poly 1≤20)
    (D : PoleData M.overhead.toNat) (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) :
    (MixedCubicNative.OnCubic M F N.poly).card≤budget (PadeNativeQuotient.axis N.poly 1) := by
  let k : Fin 21 := ⟨PadeNativeQuotient.axis N.poly 1,by omega⟩
  obtain ⟨plan,ok⟩ := verified k
  have win := windows k.val plan ok M.overhead.toNat lo hi
  have covers : CubicLinearExit.price≤budget k.val := by
    unfold budget
    split <;> decide
  exact CubicContact.count F lo hi N gp cubic seed small D nodes res _ covers win

#print axioms count
end Checkpoint.CubicPrice

end Merged_CP_CubicPrice

-- merge9 module CP_CubicSurfacePayment
section Merged_CP_CubicSurfacePayment

set_option Elab.async false
set_option autoImplicit false
namespace Checkpoint.CubicSurfacePayment
open Finset Polynomial
open K1 (I K)
open K1_14 (atMark Equation)
open K1_14_3 (SeedField Surface)
open K1_14_4 (seedDegree)
open K1_14_2_2_2_1 (seedDegree_le)
open K1_14_1 (PoleData nodeL MarkResidues)
open LightPacketGeometry (Model Family OnSurface)
open Research6966 Research6969
open scoped Classical

/-- When the retained ordinate is large, the same labels satisfy both the
surface interpolation bound and the uniform cubic contact bound. -/
theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (cubic : G.graphDegree=3) (small : K1_14_2_2_2_1.seedDegree N.poly≤32)
    (H : Equation) (hn : H≠0) (grade : 64≤H.natDegree) (cap : H.natDegree≤82)
    (roots : ∀ z∈T, atMark H (M.label z) (F.scalar z)=0)
    (owns : ∀ z∈T, ∃ q : Surface, N.poly∈q.asIdeal ∧ OnSurface F q z)
    (contact : T.card≤45000000000000000) :
    240500000000000000+T.card ≤ DirectionalPrice.markAllowance+
      124918752822840*H.natDegree+1605290827928*seedDegree H := by
  have ord : 2≤G.graphDegree := by omega
  have char : (2*G.graphDegree-1)*32<K1.p := by rw [cubic]; decide
  have fit : 179720≤Fintype.card I := by rw [Fintype.card_fin]; decide
  have surface := NativeSurfaceCount.price_equation F sub hn N gp ord (by decide : 0<32)
    ((seedDegree_le ..).mp small) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char
    (d:=133399) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz=>by obtain ⟨q,hq,mark⟩ := owns z hz; exact NativeGraphMarks.mark_law N gp hq mark)
    (fun z hz=>roots z hz)
  have rounded := NativeSurfaceCount.round_price surface
  rw [show Fintype.card I=262144 from Fintype.card_fin _,cubic] at rounded
  have weights : (⌈MarkedAdaptive.price 262144 133399 179720*(32:ℕ)⌉₊+4 : ℕ)=12453064 ∧
      (⌈MarkedAdaptive.price 262144 133399 179720*(3-1:ℕ)+
        ((262144-133399:ℕ):ℚ)/(179720-133399:ℕ)⌉₊+4 : ℕ)=778323 := by decide +kernel
  dsimp only at rounded
  rw [weights.1,weights.2] at rounded
  change T.card≤340913029440+H.natDegree*12453064^2+2*seedDegree H*12453064*778323 at rounded
  unfold DirectionalPrice.markAllowance
  omega

#print axioms count
end Checkpoint.CubicSurfacePayment

end Merged_CP_CubicSurfacePayment

-- merge9 module CP_CubicPowerData
section Merged_CP_CubicPowerData

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Checkpoint.CubicPower
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open Research6966
open CubicPowerRules

def row : Case :=
  ⟨⟨⟨2850,3962,869,530820⟩,701577873326080,6834052885123⟩,64,3,64,386228,33,80000⟩

private def fastCost (k : ℕ) : ℕ :=
  let w := ZSpreadFast.upF (2850*179720) 2295 k
  let g := min 3962 ((w+869)/128743)
  let t := Pade.layers 3 64 g 869 k
  let b := min (3962-3*t) ((w-t*386228+(869-t))/128743)
  let side := 160002-t*33
  let residual := if t*3≤3962 ∧ t≤869 ∧ t*386228≤w ∧ t*33≤160000 then
      ZSpreadFast.lexF b (869-t) 64 (k-t)*(side/2*(side-side/2)) else 0
  min (ZSpreadFast.lexF g 869 64 k*6400160001) residual

private theorem fastCost_eq (k : ℕ) : fastCost k=caseCost row 2295 2328 k := by
  unfold fastCost caseCost PowerBox.residual PowerBox.balanced PowerBox.boundGrade
  simp only [ZSpreadFast.lexF_eq, Nat.mul_comm 3]
  rfl

private def chunk (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chunk start n + fastCost (start+n+1)

private theorem chunk_split (start len : ℕ) : chunk 0 (start+len)=chunk 0 start+chunk start len := by
  induction len with
  | zero => simp [chunk]
  | succ n ih =>
    rw [Nat.add_succ]
    change chunk 0 (start+n) + fastCost (0+(start+n)+1) =
      chunk 0 start + (chunk start n + fastCost (start+n+1))
    rw [Nat.zero_add, ih, Nat.add_assoc]

private theorem chunk_total (n : ℕ) : HelperWindowGrouping.sumCount (fun i=>fastCost (i+1)) n=chunk 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [HelperWindowGrouping.sumCount,chunk,ih,Nat.zero_add]

private theorem block0 : chunk 0 32=626258625772090464 := by decide +kernel
private theorem prefix0 : chunk 0 32=626258625772090464 := block0
private theorem block1 : chunk 32 32=612418932586248066 := by decide +kernel
private theorem prefix1 : chunk 0 64=1238677558358338530 := by
  calc
    chunk 0 64 = chunk 0 32 + chunk 32 32 := chunk_split 32 32
    _ = 1238677558358338530 := by rw [prefix0, block1]
private theorem block2 : chunk 64 32=587507507232625123 := by decide +kernel
private theorem prefix2 : chunk 0 96=1826185065590963653 := by
  calc
    chunk 0 96 = chunk 0 64 + chunk 64 32 := chunk_split 64 32
    _ = 1826185065590963653 := by rw [prefix1, block2]
private theorem block3 : chunk 96 32=547905994301330607 := by decide +kernel
private theorem prefix3 : chunk 0 128=2374091059892294260 := by
  calc
    chunk 0 128 = chunk 0 96 + chunk 96 32 := chunk_split 96 32
    _ = 2374091059892294260 := by rw [prefix2, block3]
private theorem block4 : chunk 128 32=504626118600336632 := by decide +kernel
private theorem prefix4 : chunk 0 160=2878717178492630892 := by
  calc
    chunk 0 160 = chunk 0 128 + chunk 128 32 := chunk_split 128 32
    _ = 2878717178492630892 := by rw [prefix3, block4]
private theorem block5 : chunk 160 32=463487880214256186 := by decide +kernel
private theorem prefix5 : chunk 0 192=3342205058706887078 := by
  calc
    chunk 0 192 = chunk 0 160 + chunk 160 32 := chunk_split 160 32
    _ = 3342205058706887078 := by rw [prefix4, block5]
private theorem block6 : chunk 192 32=424527343115246810 := by decide +kernel
private theorem prefix6 : chunk 0 224=3766732401822133888 := by
  calc
    chunk 0 224 = chunk 0 192 + chunk 192 32 := chunk_split 192 32
    _ = 3766732401822133888 := by rw [prefix5, block6]
private theorem block7 : chunk 224 32=387647466741150803 := by decide +kernel
private theorem prefix7 : chunk 0 256=4154379868563284691 := by
  calc
    chunk 0 256 = chunk 0 224 + chunk 224 32 := chunk_split 224 32
    _ = 4154379868563284691 := by rw [prefix6, block7]
private theorem block8 : chunk 256 32=352727271076770664 := by decide +kernel
private theorem prefix8 : chunk 0 288=4507107139640055355 := by
  calc
    chunk 0 288 = chunk 0 256 + chunk 256 32 := chunk_split 256 32
    _ = 4507107139640055355 := by rw [prefix7, block8]
private theorem block9 : chunk 288 32=319801010326595946 := by decide +kernel
private theorem prefix9 : chunk 0 320=4826908149966651301 := by
  calc
    chunk 0 320 = chunk 0 288 + chunk 288 32 := chunk_split 288 32
    _ = 4826908149966651301 := by rw [prefix8, block9]
private theorem block10 : chunk 320 32=288760866945482222 := by decide +kernel
private theorem prefix10 : chunk 0 352=5115669016912133523 := by
  calc
    chunk 0 352 = chunk 0 320 + chunk 320 32 := chunk_split 320 32
    _ = 5115669016912133523 := by rw [prefix9, block10]
private theorem block11 : chunk 352 32=259581626797670673 := by decide +kernel
private theorem prefix11 : chunk 0 384=5375250643709804196 := by
  calc
    chunk 0 384 = chunk 0 352 + chunk 352 32 := chunk_split 352 32
    _ = 5375250643709804196 := by rw [prefix10, block11]
private theorem block12 : chunk 384 32=232142476484275050 := by decide +kernel
private theorem prefix12 : chunk 0 416=5607393120194079246 := by
  calc
    chunk 0 416 = chunk 0 384 + chunk 384 32 := chunk_split 384 32
    _ = 5607393120194079246 := by rw [prefix11, block12]
private theorem block13 : chunk 416 32=206482098970916955 := by decide +kernel
private theorem prefix13 : chunk 0 448=5813875219164996201 := by
  calc
    chunk 0 448 = chunk 0 416 + chunk 416 32 := chunk_split 416 32
    _ = 5813875219164996201 := by rw [prefix12, block13]
private theorem block14 : chunk 448 32=182448385939202372 := by decide +kernel
private theorem prefix14 : chunk 0 480=5996323605104198573 := by
  calc
    chunk 0 480 = chunk 0 448 + chunk 448 32 := chunk_split 448 32
    _ = 5996323605104198573 := by rw [prefix13, block14]
private theorem block15 : chunk 480 32=159984275203624882 := by decide +kernel
private theorem prefix15 : chunk 0 512=6156307880307823455 := by
  calc
    chunk 0 512 = chunk 0 480 + chunk 480 32 := chunk_split 480 32
    _ = 6156307880307823455 := by rw [prefix14, block15]
private theorem block16 : chunk 512 32=139117070767023207 := by decide +kernel
private theorem prefix16 : chunk 0 544=6295424951074846662 := by
  calc
    chunk 0 544 = chunk 0 512 + chunk 512 32 := chunk_split 512 32
    _ = 6295424951074846662 := by rw [prefix15, block16]
private theorem block17 : chunk 544 32=119795417032876282 := by decide +kernel
private theorem prefix17 : chunk 0 576=6415220368107722944 := by
  calc
    chunk 0 576 = chunk 0 544 + chunk 544 32 := chunk_split 544 32
    _ = 6415220368107722944 := by rw [prefix16, block17]
private theorem block18 : chunk 576 32=101948674127459826 := by decide +kernel
private theorem prefix18 : chunk 0 608=6517169042235182770 := by
  calc
    chunk 0 608 = chunk 0 576 + chunk 576 32 := chunk_split 576 32
    _ = 6517169042235182770 := by rw [prefix17, block18]
private theorem block19 : chunk 608 32=85532117463930452 := by decide +kernel
private theorem prefix19 : chunk 0 640=6602701159699113222 := by
  calc
    chunk 0 640 = chunk 0 608 + chunk 608 32 := chunk_split 608 32
    _ = 6602701159699113222 := by rw [prefix18, block19]
private theorem block20 : chunk 640 32=70508316262679745 := by decide +kernel
private theorem prefix20 : chunk 0 672=6673209475961792967 := by
  calc
    chunk 0 672 = chunk 0 640 + chunk 640 32 := chunk_split 640 32
    _ = 6673209475961792967 := by rw [prefix19, block20]
private theorem block21 : chunk 672 32=56816882650813767 := by decide +kernel
private theorem prefix21 : chunk 0 704=6730026358612606734 := by
  calc
    chunk 0 704 = chunk 0 672 + chunk 672 32 := chunk_split 672 32
    _ = 6730026358612606734 := by rw [prefix20, block21]
private theorem block22 : chunk 704 32=44411331925811660 := by decide +kernel
private theorem prefix22 : chunk 0 736=6774437690538418394 := by
  calc
    chunk 0 736 = chunk 0 704 + chunk 704 32 := chunk_split 704 32
    _ = 6774437690538418394 := by rw [prefix21, block22]
private theorem block23 : chunk 736 32=33234919492501970 := by decide +kernel
private theorem prefix23 : chunk 0 768=6807672610030920364 := by
  calc
    chunk 0 768 = chunk 0 736 + chunk 736 32 := chunk_split 736 32
    _ = 6807672610030920364 := by rw [prefix22, block23]
private theorem block24 : chunk 768 32=23255038277752903 := by decide +kernel
private theorem prefix24 : chunk 0 800=6830927648308673267 := by
  calc
    chunk 0 800 = chunk 0 768 + chunk 768 32 := chunk_split 768 32
    _ = 6830927648308673267 := by rw [prefix23, block24]
private theorem block25 : chunk 800 32=14413732282240637 := by decide +kernel
private theorem prefix25 : chunk 0 832=6845341380590913904 := by
  calc
    chunk 0 832 = chunk 0 800 + chunk 800 32 := chunk_split 800 32
    _ = 6845341380590913904 := by rw [prefix24, block25]
private theorem block26 : chunk 832 32=6670773442251804 := by decide +kernel
private theorem prefix26 : chunk 0 864=6852012154033165708 := by
  calc
    chunk 0 864 = chunk 0 832 + chunk 832 32 := chunk_split 832 32
    _ = 6852012154033165708 := by rw [prefix25, block26]
private theorem block27 : chunk 864 32=871321045383627 := by decide +kernel
private theorem prefix27 : chunk 0 896=6852883475078549335 := by
  calc
    chunk 0 896 = chunk 0 864 + chunk 864 32 := chunk_split 864 32
    _ = 6852883475078549335 := by rw [prefix26, block27]
private theorem block28 : chunk 896 32=0 := by decide +kernel
private theorem prefix28 : chunk 0 928=6852883475078549335 := by
  calc
    chunk 0 928 = chunk 0 896 + chunk 896 32 := chunk_split 896 32
    _ = 6852883475078549335 := by rw [prefix27, block28]
private theorem block29 : chunk 928 3=0 := by decide +kernel
private theorem prefix29 : chunk 0 931=6852883475078549335 := by
  calc
    chunk 0 931 = chunk 0 928 + chunk 928 3 := chunk_split 928 3
    _ = 6852883475078549335 := by rw [prefix28, block29]

private theorem bill : total row 2295 2328 = 6852883475078549335 := by
  calc
    _ = HelperWindowGrouping.sumCount (fun i => fastCost (i+1)) 931 :=
      congrArg (fun f => HelperWindowGrouping.sumCount f 931) (funext fun i => (fastCost_eq (i+1)).symm)
    _ = chunk 0 931 := chunk_total 931
    _ = _ := prefix29

private theorem first_room : due row 2295 6852883475078549335 < supply row 2295 := by
  unfold supply
  rw [← ZVol.volF_eq]
  decide +kernel

private theorem last_room : due row 2328 6852883475078549335 < supply row 2328 := by
  unfold supply
  rw [← ZVol.volF_eq]
  decide +kernel

theorem checked : Positive row 2295 2328 :=
by
  constructor
  · change due row 2295 (total row 2295 2328) < supply row 2295
    rw [bill]
    exact first_room
  · change due row 2328 (total row 2295 2328) < supply row 2328
    rw [bill]
    exact last_room

private theorem node_num :
    262144 * P1_7_1_2.sixPerNode 1112 869 = 6 * 701577873326080 := by decide +kernel

private theorem nodes : P1_7_1.nodeRows row.shape = row.bank.nodeRows := by
  have six := P1_7_1_2.six_nodeRows row.shape (by decide) (by decide)
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (six.trans node_num)

private theorem pole_bool :
    Nat.ble (Nat.add (PoleAffine6970.chargePrefix 3963 870 3094)
      (ZPoleFast.tailSumF 3962 869 1738)) 6834052885123 = true := by decide +kernel

private theorem pole : P1_7_1.groupedPoleMoment row.shape.B row.shape.J ≤ row.bank.poleMoment :=
  ZPoleFast.certified_of_fast 3962 869 6834052885123 (by decide) pole_bool

theorem ranks : P3_7_1.BankOK row.bank := ⟨nodes,pole,by decide⟩

#print axioms checked
#print axioms ranks
end
end Checkpoint.CubicPower

end Merged_CP_CubicPowerData

-- merge9 module CP_CubicPower
section Merged_CP_CubicPower

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Checkpoint.CubicPower
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open Research6966
open CubicPowerRules

/-- Sixty-four sheets owned by the cubic force too many powers in the
physical rows as soon as its total seed degree reaches 33. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G)
    (gp : G.primitive) (degree : G.graphDegree=3) (seed : 33≤K1_14_2_2_2_1.seedDegree N.poly)
    {S : Finset Surface} {H : Equation}
    (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q∈S,Parent q) (pass : ∀ q∈S,TerminalBanks.Pass crt word 179720 Research6969.SpreadCatalogue.shape q) :
    H.natDegree≤63 := by
  classical
  by_contra! high
  obtain ⟨ys,v,num,graph⟩ := OwnedSpread.samples N on geo high
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp,degree,slope] at wt
  have floor : 386228 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  apply CubicPowerRules.excluded row (by omega) lo hi (by decide) (by decide) (by decide)
    (by decide) (by decide) ranks (by decide) (by decide) checked crt word
    (show TerminalBanks.inside row.shape Research6969.SpreadCatalogue.shape by unfold TerminalBanks.inside; decide)
    (fun q hq=>geo q (mem_filter.mp hq).1) (fun q hq=>pass q (mem_filter.mp hq).1) on.1 high gp
    degree N phys floor seed ys v num (by decide) graph

#print axioms bound
end
end Checkpoint.CubicPower

end Merged_CP_CubicPower

-- merge9 module CP_CubicPayment
section Merged_CP_CubicPayment

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Checkpoint.CubicPayment
open Finset Polynomial
open K1 (K I p)
open K1_14 (Equation Seeds atMark jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_3 (Surface Parent SeedField)
open K1_14_4 (seedDegree)
open LightPacketGeometry (Model Family word OnSurface label_injective)
open Research6966
open scoped Classical

private theorem local_cost {e v b : ℕ} (positive : 0<e) (small : e≤63) (axis : b≤411) (total : b≤v) :
    240500000000000000+DirectionalPrice.localTariff e v b≤DirectionalPrice.markAllowance+
        124918752822840*e+1605290827928*v := by
  unfold DirectionalPrice.localTariff
  apply (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (min_le_right (p*v) (p*b+v))) _) _).trans
  interval_cases e <;>
    norm_num [DirectionalPrice.rate,Lower6960.MarkedEvaluation.rate,K1.p,DirectionalPrice.markAllowance] <;> omega

/-- Charge all roots on the regular CRT family's cubic graph and the
exclusive ordinate in the original packet. -/
theorem invoice {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (cubic : G.graphDegree=3) (total : K1_14_2_2_2_1.seedDegree N.poly≤226)
    (axis : PadeNativeQuotient.axis N.poly 1≤20)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (geo : ∀ q∈S,Parent q) (pass : ∀ q∈S,TerminalBanks.Pass crt (word M) 179720 Research6969.SpreadCatalogue.shape q)
    (Q : Equation) (div : Q∣H) (qpos : 25≤Q.natDegree) (seed : seedDegree Q≤6434)
    (sep : (Q.map (algebraMap Seeds SeedField)).Separable)
    (roots : ∀ z∈T, atMark Q (M.label z) (F.scalar z)=0)
    (owns : ∀ z∈T, ∃ q : Surface, N.poly∈q.asIdeal ∧ OnSurface F q z) :
    240500000000000000+T.card ≤ DirectionalPrice.markAllowance+
        124918752822840*Q.natDegree+1605290827928*seedDegree Q := by
  classical
  have graphWords : T ⊆ Research6977.MixedCubicNative.OnCubic M F N.poly := by
    intro z hz
    obtain ⟨q,mem,mark⟩ := owns z hz
    exact mem_filter.mpr ⟨sub hz,mark N.poly mem⟩
  have paid := (card_le_card graphWords).trans (CubicPrice.count F lo hi N gp cubic total axis D nodes res)
  unfold Research6977.MixedCubicScheduleCover.budget at paid
  split at paid
  · unfold DirectionalPrice.markAllowance
    omega
  rename_i heavy
  have qle := natDegree_le_of_dvd div on.1.primitive.ne_zero
  by_cases small : Q.natDegree≤63
  · have ax := GraphAxes.cubic_middle crt (word M) lo hi N gp cubic (by omega) axis on geo pass
    obtain ⟨b,eq⟩ := div
    have nz := eq ▸ on.1.primitive.ne_zero
    rw [eq,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at ax
    have av : KoalaRect.axisDegree Q 1≤seedDegree Q := (KoalaRect.axisDegree_le_iff ..).mpr fun j =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp le_rfl j)
    have data := LightPacketRates.fixed_word F hi (subset_refl Γ)
    have W : RetainedShortening.Word 179720 133399 M.word F.scalar Γ := ⟨data.distinct,data.degree,data.hits⟩
    have counted := DirectionalPrice.count_local W sub M.label (label_injective M) Q (by omega) (by omega)
      sep (v:=seedDegree Q) le_rfl (seed.trans (by decide)) (b:=KoalaRect.axisDegree Q 1) le_rfl roots
    have meets := local_cost (by omega : 0<Q.natDegree) small (by omega) av
    omega
  · have narrow : K1_14_2_2_2_1.seedDegree N.poly≤32 := by
      by_contra! wide
      have impossible := CubicPower.bound crt (word M) lo hi N gp cubic wide on geo pass
      omega
    have gradeCap := (OwnedSpread.bound_optimized crt (word M) lo hi N gp on geo pass).1 cubic
    have nz : Q≠0 := by intro zero; rw [zero,natDegree_zero] at qpos; omega
    exact CubicSurfacePayment.count F sub hi N gp cubic narrow Q nz (by omega) (by omega) roots owns paid

#print axioms invoice
end Checkpoint.CubicPayment

end Merged_CP_CubicPayment

-- merge9 module CP_CombinedTerminal
section Merged_CP_CombinedTerminal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Checkpoint.CombinedTerminal
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Equation FX Seeds atMark atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_3 (Parent ProjectedProduct SeedField Surface)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969.JointProjection
open LightPacketGeometry (Family Model OnSurface label_injective word)
open DirectionalPrice (localTariff markAllowance ordinateCredit seedCredit)
open CombinedPacket (Cover discount count_factor)
open scoped Classical

private abbrev smallX (i : Fin 6) : ℕ := ![0,0,3891586,2724111,1945795,1556637] i
private abbrev smallY (i : Fin 6) : ℕ := ![0,0,778323,1167482,1556640,1945798] i

def smallGraphTariff (i : Fin 6) (e v : ℕ) : ℕ :=
  (2*(i.val+1)-1)*((p+1)*SmallGraph.width i) + e*smallX i^2 + 2*v*smallX i*smallY i

/-- The original geometric terminal banks fix the high-graph windows.
The two numerical checks depend on the new prefix invoice and surveyed
seed bounds. The second check uses the positive graph degree and the
off-graph bound to provide the retained grade floor. -/
structure Arithmetic (fee seedCap axisCap : ℕ) : Prop where
  highFee : fee ≤ 240500000000000000
  legalSeed : seedCap ≤ 100000
  small : ∀ e v, e ≤ 24 → v ≤ seedCap →
    fee + localTariff e v axisCap ≤ markAllowance + (ordinateCredit*e + seedCredit*v)
  smallGraph : ∀ (i : Fin 6) e v, 2 ≤ i.val → 24 < e + (10-(i.val+1)) → v ≤ seedCap →
    fee + smallGraphTariff i e v ≤ markAllowance + (ordinateCredit*e + seedCredit*v)

/-- Reduce the numerical checks to three seed values for each small
ordinate degree and one invoice for each narrow nonlinear graph. -/
theorem Arithmetic.of_endpoints {fee seedCap axisCap : ℕ}
    (highFee : fee ≤ 240500000000000000) (legalSeed : seedCap ≤ 100000) (axis : axisCap < p-1)
    (small : ∀ i : Fin 25,
      fee + localTariff i.val 0 axisCap ≤ markAllowance + ordinateCredit*i.val ∧
      fee + localTariff i.val (min seedCap axisCap) axisCap ≤
        markAllowance + (ordinateCredit*i.val + seedCredit*min seedCap axisCap) ∧
      fee + localTariff i.val (min seedCap (axisCap+1)) axisCap ≤
        markAllowance + (ordinateCredit*i.val + seedCredit*min seedCap (axisCap+1)))
    (narrow : ∀ i : Fin 6, 2 ≤ i.val →
      fee + smallGraphTariff i (25-(10-(i.val+1))) seedCap ≤
        markAllowance + (ordinateCredit*(25-(10-(i.val+1))) + seedCredit*seedCap)) :
    Arithmetic fee seedCap axisCap := by
  refine ⟨highFee, legalSeed, ?_, ?_⟩
  · intro e v degree seed
    obtain ⟨zero,mid,upper⟩ := small ⟨e, Nat.lt_succ_of_le degree⟩
    dsimp only at zero mid upper
    unfold localTariff at zero mid upper ⊢
    by_cases width : v ≤ axisCap
    · have first {x : ℕ} (hx : x ≤ axisCap) : min (p*x) (p*axisCap+x) = p*x :=
        min_eq_left ((Nat.mul_le_mul_left p hx).trans (Nat.le_add_right _ _))
      rw [first (Nat.zero_le _)] at zero
      rw [first (min_le_right ..)] at mid
      rw [first width]
      have atMost := le_min seed width
      interval_cases e <;> norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        ordinateCredit, seedCredit] at zero mid ⊢ <;> omega
    · have next : axisCap+1 ≤ v := by omega
      have latter {x : ℕ} (hx : axisCap+1 ≤ x) : min (p*x) (p*axisCap+x) = p*axisCap+x := by
        apply min_eq_right
        have step := Nat.mul_le_mul_left (p-1) hx
        norm_num [K1.p] at axis step ⊢
        omega
      rw [min_eq_right (next.trans seed), latter le_rfl] at upper
      rw [latter next]
      interval_cases e <;> norm_num [DirectionalPrice.rate, Lower6960.MarkedEvaluation.rate, K1.p,
        ordinateCredit, seedCredit] at upper ⊢ <;> omega
  · intro i e v pos degree seed
    have cap := narrow i pos
    fin_cases i <;> norm_num at pos
    all_goals norm_num [smallGraphTariff, smallX, smallY, SmallGraph.width, K1.p,
      ordinateCredit, seedCredit] at degree cap ⊢; omega

private theorem tariff_mono {e v b c : ℕ} (axis : b ≤ c) :
    localTariff e v b ≤ localTariff e v c := by
  unfold localTariff
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_min le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ axis) _))) _

private theorem small_fit {fee seedCap axisCap e v b : ℕ} (A : Arithmetic fee seedCap axisCap)
    (g : e ≤ 24) (s : v ≤ seedCap) (x : b ≤ axisCap) :
    fee + localTariff e v b ≤ markAllowance + (ordinateCredit*e + seedCredit*v) :=
  (Nat.add_le_add_left (tariff_mono x) fee).trans (A.small e v g s)

private theorem axis_budget {e v b : ℕ} (pos : 0<e)
    (window : (e≤26 ∧ b≤2844) ∨ (e≤36 ∧ b≤1437) ∨ (e≤63 ∧ b≤492)) :
    240500000000000000+localTariff e v b ≤ markAllowance+(ordinateCredit*e+seedCredit*v) := by
  unfold localTariff
  apply (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (min_le_right (p*v) (p*b+v))) _) _).trans
  rcases window with ⟨grade,axis⟩ | ⟨grade,axis⟩ | ⟨grade,axis⟩ <;>
    interval_cases e <;> norm_num [DirectionalPrice.rate,Lower6960.MarkedEvaluation.rate,K1.p,
      markAllowance,ordinateCredit,seedCredit] <;> omega

private theorem axis_factor {a b : Equation} (bn : b ≠ 0) (ab : a ∣ b) :
    axisDegree a 1 ≤ axisDegree b 1 := by
  obtain ⟨d,eq⟩ := ab
  have nz := eq ▸ bn
  rw [eq,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

private theorem small_floor (i : Fin 6) (small : i.val+1≤2) : GraphOnDegree.seedFloor i≤148 := by
  fin_cases i <;> first | decide | (simp at small)

private theorem middle_five (i : Fin 6) {w : ℕ} (deg : i.val+1=5)
    (lo : SmallGraph.width i<w) (hi : w<GraphOnDegree.seedFloor i) : 6≤w ∧ w≤827 := by
  fin_cases i <;> simp [SmallGraph.width,GraphOnDegree.seedFloor] at *; omega

private theorem middle_four (i : Fin 6) {w : ℕ} (deg : i.val+1=4)
    (lo : SmallGraph.width i<w) (hi : w<GraphOnDegree.seedFloor i) : 8≤w ∧ w≤394 := by
  fin_cases i <;> simp [SmallGraph.width,GraphOnDegree.seedFloor] at *; omega

private theorem middle_three (i : Fin 6) {w : ℕ} (deg : i.val+1=3)
    (hi : w<GraphOnDegree.seedFloor i) : w≤226 := by
  fin_cases i <;> simp [GraphOnDegree.seedFloor] at *; omega

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

/-- The same small-width graph price as the original terminal, with the
actual seed and grade left visible in the invoice. -/
private theorem small_graph_count {T : Finset K} (F : Family M Γ) (sub : T ⊆ Γ)
    (hi : M.overhead.toNat ≤ 2328) {G : Pade.Row SeedField}
    (N : PadeNativeQuotient.Native G) (gp : G.primitive) (i : Fin 6)
    (deg : G.graphDegree = i.val+1) (pos : 2 ≤ i.val) (cap : K1_14_2_2_2_1.seedDegree N.poly ≤ SmallGraph.width i)
    (H : Equation) (nz : H ≠ 0) (on : ∀ z ∈ T, atMark H (M.label z) (F.scalar z) = 0)
    (owns : ∀ z ∈ T, ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z) :
    T.card ≤ smallGraphTariff i H.natDegree (seedDegree H) := by
  have ip : 0 < SmallGraph.width i := by fin_cases i <;> decide
  have char : (2*G.graphDegree-1)*SmallGraph.width i < p := by
    rw [deg]
    fin_cases i <;> decide
  have fit : 179720 ≤ Fintype.card I := by rw [Fintype.card_fin]; decide
  have tally := Research6969.NativeSurfaceCount.price_equation F sub nz N gp (by omega) ip
    ((K1_14_2_2_2_1.seedDegree_le ..).mp cap) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char
    (d := 133399) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz => by obtain ⟨q, owner, mark⟩ := owns z hz; exact NativeGraphMarks.mark_law N gp owner mark)
    on
  have rounded := Research6969.NativeSurfaceCount.round_price tally
  rw [show Fintype.card I = 262144 from Fintype.card_fin _, deg, show i.val+1-1 = i.val by omega] at rounded
  have weights : (⌈Research6969.MarkedAdaptive.price 262144 133399 179720*SmallGraph.width i⌉₊+4 : ℕ) = smallX i ∧
      (⌈Research6969.MarkedAdaptive.price 262144 133399 179720*i.val+
        ((262144-133399:ℕ):ℚ)/(179720-133399:ℕ)⌉₊+4 : ℕ) = smallY i := by
    fin_cases i <;> first | (simp at pos; done) | decide +kernel
  dsimp only at rounded
  rw [weights.1, weights.2] at rounded
  exact rounded

private theorem graph_count (P : Cover F crt Γ)
    {fee seedCap axisCap : ℕ} (A : Arithmetic fee seedCap axisCap)
    (invoice : P.Invoice ordinateCredit seedCredit fee)
    (seed : seedDegree P.equation ≤ seedCap) (axis : axisDegree P.equation 1 ≤ axisCap)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Pade.Row SeedField} (N : PadeNativeQuotient.Native G) (gp : G.primitive)
    (i : Fin 6) (degree : G.graphDegree = i.val+1)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) 10)
    (project : ProjectedProduct P.parents P.equation) (large : 24 < P.equation.natDegree) :
    Γ.card ≤ markAllowance := by
  classical
  obtain ⟨H,J,on,off,offDeg,_⟩ := NearTerminal.partition P.geometry project 10 (by omega) N gp control
  change Product (NearBook.outside N.poly P.parents) J at off
  have union : NearBook.outside N.poly P.parents ∪ NearBook.owning N.poly P.parents = P.parents := by
    ext q
    simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter]
    tauto
  obtain ⟨Q,eq,dvd,qn,deg,sep⟩ := Research6969.JointProjection.exclusive off (Or.inl on.1) (union ▸ P.projected)
  have jn := off.primitive.ne_zero
  have addSeed : seedDegree J + seedDegree Q = seedDegree P.equation := by
    rw [eq,K1_14_4.seedDegree_mul jn qn]
  have lowJ : J.natDegree ≤ 9 := by rw [degree] at offDeg; omega
  have axisQ := (axis_factor project.primitive.ne_zero (eq ▸ dvd_mul_left Q J)).trans axis
  have qSeed : seedDegree Q ≤ seedCap := by omega
  have legJ : seedDegree J ≤ 100000 := (show seedDegree J ≤ seedCap by omega).trans A.legalSeed
  have legQ := qSeed.trans A.legalSeed
  let val (z : K) : Equation →+* FX := eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let rem := Γ \ P.paid
  let offLabels := rem.filter (fun z => val z J=0)
  let rest := rem \ offLabels
  have offSub : offLabels ⊆ rem := filter_subset ..
  have remainSub : rem ⊆ Γ := sdiff_subset
  have restSub : rest ⊆ Γ := sdiff_subset.trans remainSub
  have size : rest.card + offLabels.card = rem.card := card_sdiff_add_card_eq_card offSub
  have partition : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  have offNet : offLabels.card ≤ ordinateCredit*J.natDegree + seedCredit*seedDegree J := by
    by_cases j0 : J.natDegree = 0
    · have unit := Research6969.JointOwnership.zero_grade_unit off.primitive j0
      have empty : offLabels = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
        (unit.map (val z)).ne_zero (mem_filter.mp hz).2
      simp [empty]
    · exact (count_factor F hi (offSub.trans remainSub) J off.primitive off.separable
        (by omega) legJ (fun z hz => (mem_filter.mp hz).2)).trans
        (CombinedPacket.off_credit lowJ (Nat.pos_of_ne_zero j0))
  have roots (z : K) (hz : z ∈ rest) :
      val z Q = 0 ∧ ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z := by
    obtain ⟨hrem,away⟩ := mem_sdiff.mp hz
    have miss : val z J ≠ 0 := fun zero => away (mem_filter.mpr ⟨hrem,zero⟩)
    obtain ⟨mem,unpaid⟩ := mem_sdiff.mp hrem
    obtain ⟨q,hq,mark⟩ := (P.covers z mem).resolve_left unpaid
    have fromMark {f : Equation} (inside : C f ∈ q.asIdeal) : val z f = 0 := by
      simpa only [val,jetAt,eval₂_C,coe_eval₂RingHom] using mark (C f) inside
    have zero := fromMark (project.vanishes q hq)
    rw [eq,map_mul] at zero
    refine ⟨(mul_eq_zero.mp zero).resolve_left miss,q,?_,mark⟩
    by_contra no
    exact miss (fromMark (off.vanishes (mem_filter.mpr ⟨hq,no⟩)))
  have qRoots (z : K) (hz : z ∈ rest) : atMark Q (M.label z) (F.scalar z) = 0 := (roots z hz).1
  have qOwn (z : K) (hz : z ∈ rest) : ∃ q : Surface, N.poly ∈ q.asIdeal ∧ OnSurface F q z :=
    (roots z hz).2
  have qPrim := (Research6969.JointProjection.remainder (Or.inl on.1) dvd).1
  have qle := natDegree_le_of_dvd dvd on.1.primitive.ne_zero
  have fees := A.highFee
  have discountEq : discount ordinateCredit seedCredit P.equation =
      (ordinateCredit*J.natDegree + seedCredit*seedDegree J) +
      (ordinateCredit*Q.natDegree + seedCredit*seedDegree Q) := by
    unfold discount
    rw [← deg, ← addSeed, Nat.mul_add, Nat.mul_add]
    omega
  have finish (paid : fee + rest.card ≤ markAllowance + (ordinateCredit*Q.natDegree + seedCredit*seedDegree Q)) :
      Γ.card ≤ markAllowance := by
    unfold Cover.Invoice at invoice
    omega
  by_cases small : Q.natDegree ≤ 24
  · have counted := count_factor F hi restSub Q qPrim sep (by omega) legQ qRoots
    have paid := small_fit A small qSeed axisQ
    apply finish
    omega
  by_cases high : GraphOnDegree.seedFloor i ≤ K1_14_2_2_2_1.seedDegree N.poly
  · have bound := GraphOnDegree.bound crt (word M) lo hi N gp i degree high on P.geometry P.terminal
    omega
  by_cases quadratic : G.graphDegree ≤ 2
  · have floor := small_floor i (by omega)
    have counted := LightPacketQuadratic.graph_price M F rest restSub (by omega) (by omega)
      N.poly (NativeGraphMarks.slope_degree N gp) ((HelperWeightCap.native_degree N gp).le.trans quadratic)
      (by omega) (fun z hz => by obtain ⟨q,owns,mark⟩ := qOwn z hz; exact mark N.poly owns)
    unfold markAllowance
    apply finish
    unfold markAllowance
    omega
  by_cases narrow : K1_14_2_2_2_1.seedDegree N.poly ≤ SmallGraph.width i
  · have counted := small_graph_count F restSub hi N gp i degree (by omega) narrow Q qn qRoots qOwn
    have room := A.smallGraph i Q.natDegree (seedDegree Q) (by omega) (by omega) qSeed
    apply finish
    omega
  have spread := OwnedSpread.bound_optimized crt (word M) lo hi N gp on P.geometry P.terminal
  have localPay (win : (Q.natDegree≤26 ∧ axisDegree Q 1≤2844) ∨
      (Q.natDegree≤36 ∧ axisDegree Q 1≤1437) ∨ (Q.natDegree≤63 ∧ axisDegree Q 1≤492)) :
      Γ.card ≤ markAllowance := by
    have grade : Q.natDegree < 64 := by rcases win with ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ <;> omega
    have counted := count_factor F hi restSub Q qPrim sep grade legQ qRoots
    have paid := axis_budget (v := seedDegree Q) (by omega : 0<Q.natDegree) win
    apply finish
    omega
  by_cases six : G.graphDegree = 6
  · have bound := spread.2.2.2 six
    omega
  by_cases five : G.graphDegree = 5
  · obtain ⟨l,r⟩ := middle_five i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans five) (by omega) (by omega)
    have b := QuintAxis.bound crt (word M) lo hi N gp five l r on P.geometry P.terminal
    exact localPay (Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.2.1 five)),
      (axis_factor on.1.primitive.ne_zero dvd).trans b⟩)
  by_cases four : G.graphDegree = 4
  · obtain ⟨l,r⟩ := middle_four i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans four) (by omega) (by omega)
    have b := GraphAxes.quart crt (word M) lo hi N gp four l r on P.geometry P.terminal
    exact localPay (Or.inr (Or.inl ⟨qle.trans (Nat.le_of_lt_succ (spread.2.1 four)),
      (axis_factor on.1.primitive.ne_zero dvd).trans b⟩))
  have cubic : G.graphDegree = 3 := by omega
  have cubicSeed := middle_three i (w := K1_14_2_2_2_1.seedDegree N.poly) (degree.symm.trans cubic) (by omega)
  by_cases wide : 21 ≤ PadeNativeQuotient.axis N.poly 1
  · rcases GraphAxes.cubic crt (word M) lo hi N gp cubic wide cubicSeed on P.geometry P.terminal with ⟨g,b⟩ | ⟨g,b⟩
    · exact localPay (Or.inr (Or.inr ⟨qle.trans g,(axis_factor on.1.primitive.ne_zero dvd).trans b⟩))
    · exact localPay (Or.inr (Or.inl ⟨qle.trans g,((axis_factor on.1.primitive.ne_zero dvd).trans b).trans (by decide)⟩))
  have cubicWords : rest ⊆ Research6977.MixedCubicNative.OnCubic M F N.poly := by
    intro z hz
    obtain ⟨q,mem,mark⟩ := qOwn z hz
    exact mem_filter.mpr ⟨restSub hz,mark N.poly mem⟩
  have contact := (card_le_card cubicWords).trans (CubicPrice.count F lo hi N gp cubic cubicSeed (by omega) D nodes res)
  unfold Research6977.MixedCubicScheduleCover.budget at contact
  split at contact
  · apply finish
    unfold markAllowance ordinateCredit seedCredit
    omega
  rename_i heavy
  by_cases medium : Q.natDegree ≤ 63
  · have b := GraphAxes.cubic_middle crt (word M) lo hi N gp cubic (by omega) (by omega) on P.geometry P.terminal
    exact localPay (Or.inr (Or.inr ⟨medium,
      ((axis_factor on.1.primitive.ne_zero dvd).trans b).trans (by decide)⟩))
  have narrowCubic : K1_14_2_2_2_1.seedDegree N.poly ≤ 32 := by
    by_contra! wideCubic
    have bound := CubicPower.bound crt (word M) lo hi N gp cubic wideCubic on P.geometry P.terminal
    omega
  have counted := CubicSurfacePayment.count F restSub hi N gp cubic narrowCubic Q qn (by omega)
    (qle.trans (Nat.le_of_lt_succ (spread.1 cubic))) qRoots qOwn contact
  change 240500000000000000 + rest.card ≤
    markAllowance + ordinateCredit*Q.natDegree + seedCredit*seedDegree Q at counted
  apply finish
  omega

/-- Count every mark covered by the combined native product. The only
invoice obligations are inequalities on the fee and the numerical caps. -/
theorem count (P : Cover F crt Γ)
    {fee seedCap axisCap : ℕ} (A : Arithmetic fee seedCap axisCap)
    (invoice : P.Invoice ordinateCredit seedCredit fee)
    (seed : seedDegree P.equation ≤ seedCap) (axis : axisDegree P.equation 1 ≤ axisCap)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ markAllowance := by
  by_cases small : P.equation.natDegree ≤ 24
  · exact P.count_small hi (subset_refl Γ) invoice (by omega) (seed.trans A.legalSeed) (small_fit A small seed axis)
  obtain ⟨G,gp,cap,controlled⟩ := P.classify lo hi (by omega)
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  have pos : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  let i : Fin 6 := ⟨G.graphDegree - 1, by omega⟩
  have eq : G.graphDegree = i.val + 1 := by dsimp [i]; omega
  have proj := P.projected.resolve_right (fun ⟨_,one⟩ => by rw [one,natDegree_one] at small; simp at small)
  exact graph_count P A invoice seed axis lo hi nodes res N gp i eq controlled proj (by omega)

/-- Assemble two paid prefix covers on the same CRT and count every mark. -/
theorem count_of_prefixes {A B : Finset K} (L : Cover F crt A) (R : Cover F crt B)
    (split : Γ ⊆ A ∪ B) {leftFee rightFee seedCap axisCap : ℕ}
    (checks : Arithmetic (leftFee + rightFee) seedCap axisCap)
    (left : L.Invoice ordinateCredit seedCredit leftFee)
    (right : R.Invoice ordinateCredit seedCredit rightFee)
    (seed : seedDegree L.equation + seedDegree R.equation ≤ seedCap)
    (axis : axisDegree L.equation 1 + axisDegree R.equation 1 ≤ axisCap)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ markAllowance := by
  obtain ⟨P, _, _, _, invoice, _, vsum, asum⟩ := CombinedPacket.combine_billed L R split left right
  exact count P checks invoice (vsum.trans seed) ((asum 1).trans axis) lo hi nodes res

#print axioms Arithmetic.of_endpoints
#print axioms count
#print axioms count_of_prefixes
end
end Checkpoint.CombinedTerminal

end Merged_CP_CombinedTerminal

-- merge9 module CP_HigherPinnedPrefix
section Merged_CP_HigherPinnedPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

namespace Checkpoint.HigherPinnedPrefix

noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open K1_14_4 (seedDegree_le_iff)
open P1_7_4 (Mass)
open Research6966
open LightPacket (Band Pricing freeCutoff headCutoff)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open Lower6960.Prefix6969Main (Plan)
open Research6975.AxisProjection (axisMap axis_injective axis_degree_le ambientPoint ambient_mem)
open DirectionalPrice (markAllowance ordinateCredit seedCredit)
open CombinedPacket (Cover)
open scoped Classical BigOperators

/-- Free-row suppliers share the geometry and pricing proof. Each bank
provides its own physical rectangle through the full height window. -/
structure FreeRows where
  bank : Fin 18 → P1_7.Bank
  reserve : Fin 18 → ℕ
  box : Fin 18 → Fin 2 → ℕ
  introIndices : List (Fin 18) := [1,2,3,4,5,6,7,8,9,10,11]
  width : ∀ i, 2*2328*reserve i < (bank i).shape.m*179720
  exists_row : ∀ {h : ℕ} {D : PoleData h} (crt : CRTLift D) (w : I → K1_14.L),
    2295≤h → h≤2328 → ∀ i, ∃ P ∈ KoalaRect.rectEvaluated crt w (bank i).shape
      ((bank i).shape.m*179720-2*h*reserve i-1) (box i), P≠0

def stock : FreeRows where
  bank i := ⟨(StageSources.bank i).shape,(StageSources.bank i).nodes,(StageSources.bank i).moment⟩
  reserve i := (StageSources.bank i).reserve
  box := StageSources.box
  width := by intro i; fin_cases i <;> decide
  exists_row := StageSources.free_exists

def plan (c : HigherPinnedHead.Spec) (history : List Mass) (rows : FreeRows := stock) : Plan where
  last := 17
  reserve := rows.reserve
  bank := rows.bank
  head := ⟨⟨c.shape, LightRows.nodes, LightRows.pole⟩, c.reserve, c.degree+1, 2, c.weight, c.seed+1⟩
  introIndices := rows.introIndices
  historyValues := history

private abbrev divisor (rows : FreeRows) (i : Fin 18) (r : ℕ) := (rows.reserve i+2-r)^2

/-- Directional cancellation bound at a chosen live free-row stage. -/
structure AxisCheck (c : HigherPinnedHead.Spec) (history : List Mass) (rows : FreeRows)
    (i : Fin 18) (r axisCap : ℕ) : Prop where
  stage_pos : 0 < i.val
  positive : 0 < r
  order : r ≤ rows.reserve i+1
  room : divisor rows i r ≤ r*((rows.bank i).shape.J+143*(plan c history rows).copies i)
  bound : rows.box i 1*(143*(plan c history rows).copies i) +
    (c.y*(plan c history rows).copies i)*(rows.bank i).shape.J < divisor rows i r*(axisCap+1)

structure Certificate (c : HigherPinnedHead.Spec) where
  head : HigherPinnedHead.Checked c
  history : List Mass
  rows : FreeRows := stock
  price : Pricing
  valid : (plan c history rows).Valid
  priced : price.Valid (plan c history rows) Band.near
  gradeCap : ℕ
  seedCap : ℕ
  axisCap : ℕ
  stage : Fin 18
  order : ℕ
  axis : AxisCheck c history rows stage order axisCap
  fee : ℕ
  grade : (plan c history rows).history 17 0 < ((gradeCap+1 : ℕ) : ℚ)
  seed : (plan c history rows).history 17 1 < ((seedCap+1 : ℕ) : ℚ)
  bill : price.fee + (ordinateCredit-price.retainedCredit 0)*gradeCap +
    (seedCredit-(price.retainedCredit 1+price.retainedCredit 2))*seedCap ≤ fee

private theorem source_width (c : HigherPinnedHead.Spec) (hist : List Mass) (rows : FreeRows)
    {h : ℕ} (hi : h≤2328) (i : Fin (plan c hist rows).count) :
    freeCutoff (plan c hist rows) h i+2*h*(plan c hist rows).reserve i <
      ((plan c hist rows).freeShape i).m*179720 := by
  have fit : 2*h*(plan c hist rows).reserve i < ((plan c hist rows).freeShape i).m*179720 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi)).trans_lt (rows.width i)
  change ((plan c hist rows).freeShape i).m*179720-2*h*(plan c hist rows).reserve i-1+
    2*h*(plan c hist rows).reserve i < ((plan c hist rows).freeShape i).m*179720
  omega

private theorem helper_width {c : HigherPinnedHead.Spec} (checked : HigherPinnedHead.Checked c)
    (hist : List Mass) (rows : FreeRows) {h : ℕ} (hi : h≤2328) :
    headCutoff (plan c hist rows) h+2*h*(plan c hist rows).head.reserve <
      ((plan c hist rows).head.bank.shape).m*179720 := by
  have pos := checked.top_pos hi
  change 0 < 470*179720-2*h*c.reserve at pos
  change 470*179720-2*h*c.reserve-1+2*h*c.reserve < 470*179720
  omega

private theorem origin_eq (q : Surface) (J : Ideal Ambient)
    (origin : q.asIdeal = J.comap toJet) : (ambientPoint q).asIdeal = J := by
  ext x
  have surj : Function.Surjective toJet := by
    rw [K1_14_2_2_4_1.toJet_equiv]
    exact K1_14_2_2_4_1.ambientToJet.symm.surjective
  obtain ⟨P,rfl⟩ := surj x
  rw [ambient_mem, origin, Ideal.mem_comap]

private theorem compensate (target available n cap : ℕ) (fits : n ≤ cap) :
    target*n ≤ available*n+(target-available)*cap := by
  have bound : target ≤ available+(target-available) := by omega
  exact (Nat.mul_le_mul_right n bound).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ fits) _)

private abbrev plane := axisMap.comp toJet

private theorem plane_ne {P : Jet} (nz : P≠0) : plane P≠0 := by
  apply (map_ne_zero_iff plane _).mpr nz
  apply axis_injective.comp
  rw [K1_14_2_2_4_1.toJet_equiv]
  exact K1_14_2_2_4_1.ambientToJet.symm.injective

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

def regular (F : Family M Γ) (G : Jet) := Γ.filter fun z => jetAt G (M.label z) (F.scalar z)≠0
def exceptional (F : Family M Γ) (G : Jet) := Γ.filter fun z => jetAt G (M.label z) (F.scalar z)=0

private theorem project_axis {c : HigherPinnedHead.Spec} (C : Certificate c)
    (R : LightPacket.Rows (plan c C.history C.rows) F crt) (ini : LightPacket.Initial R)
    {S : Finset Surface} (P : Cover F crt (regular F R.out.exception))
    (same : P.parents = S) (origin : ∀ q∈S, ∃ J∈ini.final, q.asIdeal=J.comap toJet)
    (nz : R.source C.stage ≠ 0)
    (freeRow : Research6975.AxisProjection.RowAxisBound (R.source C.stage) (C.rows.box C.stage 1))
    (head : Research6975.AxisProjection.RowAxisBound R.out.helper c.y) :
    KoalaRect.axisDegree P.equation 1 ≤ C.axisCap := by
  rcases P.projected with project | ⟨_,unit⟩
  · let i : Fin 18 := C.stage
    let n := (plan c C.history C.rows).copies i
    obtain ⟨k,eq⟩ := R.out.stripped i
    have rawEq : R.source i = R.out.exception^k * R.out.free i := eq
    have wp : (axisMap (toJet (R.out.free i))).degreeOf 0 ≤ C.rows.box i 1 := by
      have w := axis_degree_le freeRow
      change (plane (R.source i)).degreeOf 0 ≤ C.rows.box i 1 at w
      have prod_ne := rawEq ▸ nz
      rw [rawEq,map_mul,MvPolynomial.degreeOf_mul_eq (plane_ne (left_ne_zero_of_mul prod_ne))
        (plane_ne (right_ne_zero_of_mul prod_ne))] at w
      exact (Nat.le_add_left _ _).trans w
    have wq : (axisMap (toJet (R.out.helper^n))).degreeOf 0 ≤ c.y*n := by
      change (plane (R.out.helper^n)).degreeOf 0 ≤ c.y*n
      rw [map_pow, MvPolynomial.degreeOf_pow_eq _ _ _ (plane_ne R.out.helper_ne), Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (axis_degree_le head)
    have j : ((plan c C.history C.rows).freeShape i).J = (C.rows.bank i).shape.J := rfl
    have j' : ((plan c C.history C.rows).movingShape i).J = 143*n := by
      change n*143=143*n
      exact Nat.mul_comm _ _
    have pay := SharedAxis.projected_bound (m:=C.rows.reserve i+1) (r:=C.order) project (R.out.free_ne i)
      (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i) (R.out.no_moving i)
      (R.fixedFree i) (R.fixedMoving i) (C.valid.free_seed_small i) (C.valid.free_ode_guard i).small
      wp wq C.axis.positive C.axis.order
      (fun q hq => by
        obtain ⟨J,hJ,eq⟩ := origin q (same ▸ hq)
        rw [origin_eq q J eq]
        have kept := (mem_filter.mp hJ).1
        have props := ini.kept_geom kept
        have clear := props.2.2.2 i
        have pass := (mem_filter.mp kept).2 i C.axis.stage_pos (Nat.le_of_lt_succ i.isLt)
        exact ⟨props.1,props.2.1,clear.1,clear.2,pass.1,pass.2.1⟩)
      (by
        change divisor C.rows i C.order ≤ C.order*((C.rows.bank i).shape.J+((plan c C.history C.rows).movingShape i).J)
        rw [j']
        exact C.axis.room)
    change divisor C.rows i C.order*KoalaRect.axisDegree P.equation 1 ≤
      C.rows.box i 1*((plan c C.history C.rows).movingShape i).J+c.y*n*(C.rows.bank i).shape.J at pay
    rw [j'] at pay
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (pay.trans_lt C.axis.bound))
  · rw [unit, KoalaRect.axisDegree, map_one, MvPolynomial.degreeOf_one]
    exact Nat.zero_le _

/-- Run the stock free rows on the complement of the actual pinned
slope-one helper, recording both projected degrees on the same CRT. -/
theorem Certificate.cover {c : HigherPinnedHead.Spec} (C : Certificate c) (F : Family M Γ)
    (crt : CRTLift D) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G)
    (slope : G.natDegree=1) (degree : c.degree≤jetDegree G) (seed : c.seed≤seedDegree G) :
    ∃ P : Cover F crt (regular F G), P.Invoice ordinateCredit seedCredit C.fee ∧
      K1_14_4.seedDegree P.equation≤C.seedCap ∧ KoalaRect.axisDegree P.equation 1≤C.axisCap := by
  choose raw mem nz using C.rows.exists_row crt (word M) lo hi
  let sched := plan c C.history C.rows
  have inc (i : Fin sched.count) : raw i ∈ evaluated crt (word M) (sched.freeShape i)
      (freeCutoff sched M.overhead.toNat i) := KoalaRect.rectEvaluated_le crt (word M) _ _ _ (mem i)
  have caps (i : Fin sched.count) : RowCaps (raw i) (sched.freeShape i) := evaluated_shape crt (word M) (inc i)
  have inner := Lower6960.Prefix6969KnownHelper.common_of_le (C.head.sub crt (word M)) known
  obtain ⟨out,eq⟩ := Lower6960.Prefix6969KnownHelper.prepare_known raw sched.freeShape sched.copies
    (c.space crt (word M)) c.shape inner nz caps (C.head.head_exists crt (word M) lo hi)
    (fun Q hQ => evaluated_shape crt (word M) (KoalaRect.rectEvaluated_le crt (word M) _ _ _ hQ))
    (HelperKnownPrime.unique_from_known inner (fun H hc cop =>
      C.head.no_second crt (word M) lo hi inner hc slope degree seed cop))
  let R := LightPacket.rows_from_prepared F crt C.valid nodes res raw inc
    (source_width c C.history C.rows hi) (helper_width C.head C.history C.rows hi)
    (KoalaRect.rectEvaluated_le crt (word M) c.shape _ c.box) out
  obtain ⟨ini,B,S,paid,cap,geo,origins,covered⟩ := R.main_prefix C.priced hi nodes res
  have regEq : regular F R.out.exception = regular F G := congrArg (regular F) eq
  obtain ⟨P,payEq,parentEq⟩ := Cover.of_surfaces (F:=F) (crt:=crt) (labels:=regular F R.out.exception)
    (fun q hq => (geo q hq).1) (fun q hq => (geo q hq).2) covered
  have src (J : Ideal Ambient) (hJ : J∈ini.final) : Active J :=
    (ini.kept_geom (mem_filter.mp hJ).1).1
  have orig := fun q (hq : q∈P.parents) => origins q (parentEq ▸ hq)
  obtain ⟨gradeMeasure,seedMeasure⟩ := P.measure ini.final src orig
  have g : mass ini.final 0 ≤ C.gradeCap := by
    apply Nat.le_of_lt_succ
    have h : (mass ini.final 0 : ℚ) < ((C.gradeCap+1 : ℕ) : ℚ) := (cap 0).trans_lt C.grade
    exact_mod_cast h
  have v : mass ini.final 1 ≤ C.seedCap := by
    apply Nat.le_of_lt_succ
    have h : (mass ini.final 1 : ℚ) < ((C.seedCap+1 : ℕ) : ℚ) := (cap 1).trans_lt C.seed
    exact_mod_cast h
  have ledger : P.paid.card + (∑ k, C.price.retainedCredit k * mass ini.final k) ≤ C.price.fee := by
    simpa only [payEq, LightPacket.Pricing.charge] using paid
  have base := P.invoice_of_sources ini.final src orig C.price.retainedCredit le_rfl le_rfl ledger
  have d := compensate ordinateCredit (C.price.retainedCredit 0) P.equation.natDegree C.gradeCap
    (gradeMeasure.trans g)
  have s := compensate seedCredit (C.price.retainedCredit 1+C.price.retainedCredit 2)
    (K1_14_4.seedDegree P.equation) C.seedCap (seedMeasure.trans v)
  have invoice : P.Invoice ordinateCredit seedCredit C.fee := by
    have fee := C.bill
    unfold CombinedPacket.Cover.Invoice CombinedPacket.discount at base ⊢
    omega
  have ax := project_axis C R ini P parentEq origins (nz C.stage)
    (fun j k => KoalaRect.rectEvaluated_axis crt (word M) (mem C.stage) j k 1)
    (fun j k => KoalaRect.rectEvaluated_axis crt (word M) out.helper_mem j k 1)
  rw [← regEq]
  exact ⟨P,invoice,seedMeasure.trans v,ax⟩

/-- Charge a checked count of the helper roots to the regular prefix. All
words in the terminal count come from the original marked family. -/
theorem Certificate.count_with_root_fee {c : HigherPinnedHead.Spec} (C : Certificate c)
    (F : Family M Γ) (crt : CRTLift D) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G)
    (slope : G.natDegree=1) (degree : c.degree≤jetDegree G) (seed : c.seed≤seedDegree G)
    {rootFee : ℕ} (roots : (exceptional F G).card≤rootFee)
    (arithmetic : CombinedTerminal.Arithmetic (C.fee+rootFee) C.seedCap C.axisCap) :
    Γ.card≤markAllowance := by
  obtain ⟨P,invoice,vs,ax⟩ := C.cover F crt lo hi nodes res known slope degree seed
  let Q : Cover F crt Γ := ⟨P.paid∪exceptional F G,P.parents,P.equation,P.projected,P.geometry,P.terminal,
    fun z hz => by
      by_cases hit : jetAt G (M.label z) (F.scalar z)=0
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hz,hit⟩))
      · exact (P.covers z (mem_filter.mpr ⟨hz,hit⟩)).imp_left (mem_union_left _)⟩
  have net : Q.Invoice ordinateCredit seedCredit (C.fee+rootFee) := by
    have bound := card_union_le P.paid (exceptional F G)
    unfold CombinedPacket.Cover.Invoice at invoice ⊢
    change (P.paid∪exceptional F G).card+CombinedPacket.discount ordinateCredit seedCredit P.equation≤C.fee+rootFee
    omega
  exact CombinedTerminal.count Q arithmetic net vs ax lo hi nodes res

/-- The regular and exceptional prefixes may retain different parents
and different projection bounds. Count their native union. -/
theorem Certificate.count_with_rescue {c : HigherPinnedHead.Spec} (C : Certificate c)
    (F : Family M Γ) (crt : CRTLift D) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G)
    (slope : G.natDegree=1) (degree : c.degree≤jetDegree G) (seed : c.seed≤seedDegree G)
    (Q : Cover F crt (exceptional F G)) {rescueFee rescueSeed rescueAxis : ℕ}
    (bill : Q.Invoice ordinateCredit seedCredit rescueFee)
    (vQ : K1_14_4.seedDegree Q.equation ≤ rescueSeed) (xQ : KoalaRect.axisDegree Q.equation 1 ≤ rescueAxis)
    (arithmetic : CombinedTerminal.Arithmetic (C.fee+rescueFee) (C.seedCap+rescueSeed) (C.axisCap+rescueAxis)) :
    Γ.card≤markAllowance := by
  obtain ⟨P,invoice,vs,ax⟩ := C.cover F crt lo hi nodes res known slope degree seed
  have split : Γ⊆regular F G∪exceptional F G := by
    intro z hz
    by_cases hit : jetAt G (M.label z) (F.scalar z)=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hit⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hit⟩)
  exact CombinedTerminal.count_of_prefixes P Q split arithmetic invoice bill
    (Nat.add_le_add vs vQ) (Nat.add_le_add ax xQ) lo hi nodes res

#print axioms Certificate.cover
#print axioms Certificate.count_with_root_fee

end
end Checkpoint.HigherPinnedPrefix

end Merged_CP_HigherPinnedPrefix

-- merge9 module CP_CubicHelperWindow
section Merged_CP_CubicHelperWindow

set_option autoImplicit false
set_option Elab.async false
namespace Checkpoint.CubicHelperWindow
open Finset Polynomial K1
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Family Model)
open Research6966
open Research6977
open MixedCubicNative MixedCubicWordCount MixedCubicMarkedRow
open MixedCubicScheduleCover (Plan full)
open scoped Classical

theorem narrow {h small wide fee : ℕ} (le : small≤wide) (win : Windows h wide fee) :
    Windows h small fee := by
  intro c hc deep hd
  obtain ⟨r,W,wcap,wpos,low,high,room,fit,bill⟩ := win c hc deep hd
  have ordinary : r.ordinaryFee small≤r.ordinaryFee wide := by
    unfold Schedule.ordinaryFee MixedCubicFibre.count
    exact Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.sub_le_sub_left le _) 1)) _) _
  have extra : r.deepFee small≤r.deepFee wide := by
    unfold Schedule.deepFee
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro q _
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) 1)
  have room' : r.Room h (262144-c) deep small (131071+h-c) W :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_left _ ordinary)
      (Nat.mul_le_mul_left _ extra))) _).trans_lt room
  have cost : tariff r small≤tariff r wide := by
    unfold tariff
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)) _
  exact ⟨r,W,le.trans wcap,wpos,low,high,room',fit,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right cost 1) (Nat.mul_le_mul_left _ le))
      (Nat.div_le_div_right (Nat.mul_le_mul_left deep le))).trans bill⟩

/-- Price actual roots of any irreducible slope-one cubic in the selected source. -/
theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    {G : Jet} (gi : Irreducible G) (slope : G.natDegree=1) (deg : jetDegree G=3)
    {k fee : ℕ} (seed : seedDegree G≤40) (ax : PadeNativeQuotient.axis G 1≤k)
    (plan : Plan) (pass : plan.checkAt k fee full=true)
    (linear : CubicSmallLinear.price≤fee)
    (compulsory : 17397674102538474+54001*(MixedCubicScheduleCover.width k)≤fee)
    (D : PoleData M.overhead.toNat)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z)) :
    (OnCubic M F G).card≤fee := by
  have cap : tagWidth G≤MixedCubicScheduleCover.width k :=
    Nat.add_le_add_left (Nat.mul_le_mul_left p ax) 226
  obtain ⟨src,sa,sb⟩ := integral_with_seed G slope deg.le seed (by decide)
  by_cases low : src.A.natDegree≤1
  · let T := OnCubic M F G
    have law z (hz : z∈T) := MixedCubicNative.mark src (M.label z) (F.scalar z) (mem_filter.mp hz).2
    exact (CubicSmallLinear.linear M F T (filter_subset ..) (by omega) (by omega) src.A src.B sa sb low
      src.B_degree src.noVertical law).trans linear
  have dy : src.A.natDegree=2 := by have := src.A_degree; omega
  exact MixedCubicWordCount.count M F (by omega) (by omega) G gi slope src dy D nodes res fee
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _).trans compulsory)
    (narrow cap (MixedCubicScheduleCover.windowsAt k fee plan pass _ lo hi))

#print axioms count
end Checkpoint.CubicHelperWindow

end Merged_CP_CubicHelperWindow

-- merge9 module CP_CubicHelperBand01
section Merged_CP_CubicHelperBand01
set_option Elab.async false

-- Generated by CubicHelperGenerate.py from the checked contact schedule catalogue.
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 28000
namespace Checkpoint.CubicHelperBands
open Research6977.MixedCubicScheduleCover

private def row1 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 11 486632341448)
        (.splitDeep 32768
          (.row 4 781215261010)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 11 484096561469)
                (.splitDeep 40960
                  (.splitShortened 37124
                    (.row 3 508397149128)
                    (.row 7 392188786694))
                  (.splitShortened 37124
                    (.splitDeep 45056
                      (.row 3 508314322144)
                      (.row 4 791209545247))
                    (.splitDeep 45056
                      (.splitShortened 38812
                        (.splitDeep 43008
                          (.row 8 520423202482)
                          (.splitShortened 37968
                            (.row 3 507955829966)
                            (.row 8 520381576613)))
                        (.row 8 519665017011))
                      (.splitShortened 38812
                        (.row 3 507514510804)
                        (.splitDeep 47104
                          (.splitShortened 39656
                            (.splitDeep 46080
                              (.row 8 520002271500)
                              (.row 3 507197219742))
                            (.row 8 519623391142))
                          (.row 4 789113819288)))))))
              (.row 4 788629473734))
            (.splitDeep 49152
              (.splitShortened 47249
                (.splitDeep 40960
                  (.row 12 469726603912)
                  (.splitShortened 43874
                    (.splitDeep 45056
                      (.row 12 470908196641)
                      (.splitShortened 42187
                        (.splitDeep 47104
                          (.row 12 471498621436)
                          (.splitShortened 41343
                            (.splitDeep 48128
                              (.row 12 471794391189)
                              (.row 4 788589732560))
                            (.row 12 471462579142)))
                        (.row 12 470835740484)))
                    (.row 12 469581691596)))
                (.row 12 467073593820))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.splitDeep 51200
                          (.splitShortened 41343
                            (.row 4 788528878888)
                            (.splitDeep 50176
                              (.row 12 471444372210)
                              (.row 4 788004792159)))
                          (.row 4 787944559443))
                        (.row 12 470763284326))
                      (.row 4 786775920553))
                    (.row 12 469436779280))
                  (.row 4 784438021817))
                (.row 12 466783769189))))))
      (.splitShortened 26999
        (.row 2 642020948869)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 905467114680)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 783953676262)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 782100123081)
                    (.row 12 466638856873))
                  (.row 4 779762224345)))
              (.splitShortened 47249
                (.row 5 900695821301)
                (.row 4 779277257835))))
          (.row 5 894821829007))))
    (.row 2 624442620486)

theorem band1 : ∃ plan : Plan, plan.checkAt 6 18110000000000000 full = true :=
  ⟨row1, by decide +kernel⟩

end Checkpoint.CubicHelperBands

end Merged_CP_CubicHelperBand01

-- merge9 module CP_CubicHelperPrefix01
section Merged_CP_CubicHelperPrefix01

-- Generated by CubicHelperPrefixGenerate.py.
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000
namespace Checkpoint.CubicHelperPrefix.Band1
open Polynomial Finset
open LightPacket (Pricing Band)
open HigherPinnedPrefix (Certificate FreeRows stock plan)
open P1_7_4 (Mass)
open scoped Classical

def head : HigherPinnedHead.Spec := ⟨4939,4939,10,3,1⟩
def rows : FreeRows := {stock with introIndices:=[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]}

private theorem physical : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 186570, 869992, 5033843],
  ![21447/2, 610731/4, 2779399/4, 8470385/2],
  ![45058/9, 665665/9, 690272, 3845521],
  ![6209/2, 716045/16, 3246493/9, 6707162/3],
  ![52122/25, 768977/25, 231438, 11206591/8],
  ![54715/36, 45749/2, 231438, 11206591/8],
  ![31757/32, 924671/64, 440944/3, 790321],
  ![73681/121, 98487/11, 4895201/49, 9954025/16],
  ![73681/121, 98487/11, 4895201/49, 9954025/16],
  ![198116/441, 24926/3, 1326103/16, 9954025/16],
  ![198116/441, 24926/3, 1326103/16, 15414619/36],
  ![126599/300, 1183787/150, 8832588/121, 15414619/36],
  ![126599/300, 448217/60, 10077721/147, 6687855/22],
  ![126599/300, 11018027/1600, 11960989/196, 6687855/22],
  ![126599/300, 11018027/1600, 11960989/196, 58606174/225],
  ![806735/2209, 11018027/1600, 11960989/196, 58606174/225],
  ![806735/2209, 374176/63, 35487632/675, 58606174/225],
  ![137222/441, 374176/63, 35487632/675, 58606174/225]]

private theorem valid : (plan head history rows).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history rows) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 0, 0, 1, 1, 7, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 11, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[362355924, 362355924, 362355924, 362355924, 362355924, 362355924, 362355924, 181177962, 181177962, 181177962, 129133696, 129133696, 102544495, 102544495, 82035596, 95076710, 95076710, 231991990],[953070, 953070, 953070, 953070, 953070, 953070, 953070, 2096751, 2096751, 2096751, 3007141, 3007141, 3845931, 3845931, 4859425, 4161001, 4161001, 1595704],![123145988131800, 1608893292440, 208792791000, 3570138858],221824288741873044⟩

private theorem priced : price.Valid (plan head history rows) Band.near := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := physical
  history := history
  rows := rows
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5939
  axisCap := 2969
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 222375618560786484
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

theorem count {u : P1.Words} {del : Finset K1.I} {M : LightPacketGeometry.Model u del} {Γ : Finset K1.K}
    (F : LightPacketGeometry.Family M Γ) {D : K1_14_1.PoleData M.overhead.toNat} (crt : K1_14_1.CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (K1_14_1.nodeL i)≠0) (res : ∀ z∈Γ,K1_14_1.MarkResidues D (M.label z) (F.scalar z))
    {G : K1_14.Jet} (known : Lower6960.PrefixRows.Common (LightRows.space crt (LightPacketGeometry.word M)) G)
    (slope : G.natDegree=1) (deg : K1_14_2_2_2_1.jetDegree G=3)
    (vLow : 1≤K1_14_2_2_2_1.seedDegree G) (vHigh : K1_14_2_2_2_1.seedDegree G≤6) :
    Γ.card≤DirectionalPrice.markAllowance := by
  obtain ⟨chart,ok⟩ := CubicHelperBands.band1
  have ax : Research6966.PadeNativeQuotient.axis G 1≤6 :=
    (Research6966.PadeNativeQuotient.axis_le ..).mpr fun j i =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_2_2_2_1.seedDegree_le ..).mp vHigh j i)
  have roots := CubicHelperWindow.count F lo hi known.1 slope deg (vHigh.trans (by decide)) ax chart ok
    (by decide +kernel) (by decide +kernel) D nodes res
  apply certificate.count_with_root_fee F crt lo hi nodes res known slope deg.ge vLow roots
  apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms count
end Checkpoint.CubicHelperPrefix.Band1

end Merged_CP_CubicHelperPrefix01

-- merge9 module CP_CubicHelperBand07
section Merged_CP_CubicHelperBand07
set_option Elab.async false

-- Generated by CubicHelperGenerate.py from the checked contact schedule catalogue.
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 28000
namespace Checkpoint.CubicHelperBands
open Research6977.MixedCubicScheduleCover

private def row7 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.splitDeep 32768
          (.row 11 677025274018)
          (.row 13 646708183458))
        (.splitDeep 32768
          (.row 4 1115943412906)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 11 671161548337)
                (.splitDeep 40960
                  (.splitShortened 37124
                    (.row 3 715712625354)
                    (.row 7 535730108270))
                  (.splitShortened 37124
                    (.splitDeep 45056
                      (.row 3 715560775884)
                      (.row 4 1134266267194))
                    (.splitDeep 45056
                      (.splitShortened 38812
                        (.splitDeep 43008
                          (.row 8 737760389658)
                          (.row 3 714246304576))
                        (.row 8 736370382973))
                      (.splitShortened 38812
                        (.row 3 714094455107)
                        (.splitDeep 47104
                          (.splitShortened 39656
                            (.row 3 713512754830)
                            (.row 8 736294068880))
                          (.row 3 712780762514)))))))
              (.row 4 1129536136124))
            (.splitDeep 49152
              (.splitShortened 47249
                (.splitDeep 40960
                  (.row 12 671905816080)
                  (.splitShortened 43874
                    (.splitDeep 45056
                      (.row 8 733742219072)
                      (.splitShortened 42187
                        (.splitDeep 47104
                          (.row 8 734979597572)
                          (.splitShortened 41343
                            (.splitDeep 48128
                              (.row 8 735599454895)
                              (.row 4 1129463277306))
                            (.row 8 734904062195)))
                        (.row 8 733590369602)))
                    (.row 12 671640143503)))
                (.row 12 667041964285))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.splitDeep 51200
                          (.splitShortened 41343
                            (.row 3 712047212767)
                            (.row 9 604607917136))
                          (.row 3 711314441736))
                        (.splitDeep 51200
                          (.row 8 733514055509)
                          (.row 9 603431014878)))
                      (.row 4 1126137955320))
                    (.splitDeep 53248
                      (.row 8 730810356231)
                      (.row 9 601075890963)))
                  (.row 4 1121851807672))
                (.splitDeep 57344
                  (.row 12 666776291708)
                  (.row 9 596365643135)))))))
      (.splitShortened 26999
        (.row 2 907694154584)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1299983972414)
            (.splitDeep 81920
              (.splitShortened 47249
                (.row 4 1120963840829)
                (.splitDeep 73728
                  (.splitShortened 50624
                    (.row 4 1117565660024)
                    (.row 9 596108360690))
                  (.row 4 1113279512376)))
              (.splitShortened 47249
                (.row 5 1291236601289)
                (.splitDeep 90112
                  (.row 4 1112834390536)
                  (.row 5 1282489230163)))))
          (.row 5 1280467615503))))
    (.row 2 875467219474)

theorem band7 : ∃ plan : Plan, plan.checkAt 11 26690000000000000 full = true :=
  ⟨row7, by decide +kernel⟩

end Checkpoint.CubicHelperBands

end Merged_CP_CubicHelperBand07
