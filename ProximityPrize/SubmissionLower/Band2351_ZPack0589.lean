import ProximityPrize.SubmissionLower.R6966ProofSpreadInterval
import ProximityPrize.SubmissionLower.Band2351_ZPack0642
import ProximityPrize.SubmissionLower.Band2351_ZPoleFast
import ProximityPrize.SubmissionLower.R6966ProofNativeGraphExceptional
import ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkDegrees
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.Band2351_ZPack0534
import ProximityPrize.SubmissionLower.Band2351_ZOdeSurfaceBridge
import ProximityPrize.SubmissionLower.Band2351_ZPack0559
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.Band2351_ZNativeAffineTariff
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.R6960HelperPrefix


set_option Elab.async false

namespace B2351

section ZMerged_Z6969SpreadFast
set_option Elab.async false
set_option autoImplicit false

/-! Kernel-fast evaluator for `Research6966.SpreadInterval.costSum`.  Only explicit `Nat.*`
constants, `cond` and `Nat.rec`; proved equal to the original definition. -/

namespace ZSpreadFast
open _root_.Research6966 B2351.Research6966
open Research6969.PhysicalWindow.Fast (mn mn_eq lp)

def mx (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

theorem mx_eq (x y : ℕ) : mx x y = max x y := by
  unfold mx
  by_cases h : x ≤ y
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble x y = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, Nat.max_def, h]

theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h]

theorem cond_beq {α : Type} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have : Nat.beq a b = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h
    simp [this, h]

theorem cond_blt {α : Type} (a b : ℕ) (x y : α) : cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · simp [Nat.blt_eq.mpr h, h]
  · have : Nat.blt a b = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    simp [this, h]

theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

def affF (b s n : ℕ) : ℕ := Nat.sub (Nat.mul n b) (Nat.mul s (Nat.div (Nat.mul n (Nat.sub n 1)) 2))

def segF (b s c t n : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul s (Nat.sub n 1)) b)
    (cond (Nat.ble (Nat.mul t (Nat.sub n 1)) c)
      (cond (Nat.ble b c)
        (cond (Nat.ble (Nat.add b (Nat.mul t (Nat.sub n 1))) (Nat.add c (Nat.mul s (Nat.sub n 1))))
          (affF b s n) 0) 0) 0) 0

theorem segF_eq (b s c t n : ℕ) : segF b s c t n = SpreadLines.segment b s c t n := by
  unfold segF SpreadLines.segment affF SpreadLines.affine
  simp only [cond_ble, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h1 : s*(n-1) ≤ b <;> by_cases h2 : t*(n-1) ≤ c <;> by_cases h3 : b ≤ c <;>
    by_cases h4 : b+t*(n-1) ≤ c+s*(n-1) <;> simp [h1, h2, h3, h4]

def splitF (b s c t n pivot : ℕ) : ℕ :=
  Nat.add (segF c t b s (mn n pivot))
    (segF (Nat.sub b (Nat.mul s (mn n pivot))) s (Nat.sub c (Nat.mul t (mn n pivot))) t (Nat.sub n (mn n pivot)))

theorem splitF_eq (b s c t n pivot : ℕ) : splitF b s c t n pivot = SpreadLines.splitLower b s c t n pivot := by
  unfold splitF SpreadLines.splitLower
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq, segF_eq]

def minSumF (b s c t n : ℕ) : ℕ :=
  cond (Nat.beq s t) (segF (mn b c) s (mx b c) t n)
    (cond (Nat.blt t s)
      (splitF b s c t n (Nat.div (Nat.sub (Nat.add (Nat.sub b c) (Nat.sub s t)) 1) (Nat.sub s t)))
      (splitF c t b s n (Nat.div (Nat.sub (Nat.add (Nat.sub c b) (Nat.sub t s)) 1) (Nat.sub t s))))

theorem minSumF_eq (b s c t n : ℕ) : minSumF b s c t n = SpreadLines.minSum b s c t n := by
  unfold minSumF SpreadLines.minSum
  simp only [cond_beq, cond_blt, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq, mx_eq, segF_eq, splitF_eq]

def countF (a B J k : ℕ) : ℕ := mn k (mn (Nat.add J 1) (Nat.add (Nat.div B a) 1))
def fullF (a B J m : ℕ) : ℕ := mn m (Nat.div (Nat.sub B J) (Nat.sub a 1))
def pivotF (a B J m : ℕ) : ℕ :=
  cond (Nat.ble J B) (mn m (Nat.add (Nat.div (Nat.sub B J) (Nat.sub a 1)) 1)) 0
def lossF (a : ℕ) : ℕ := Nat.div (Nat.mul (Nat.sub a 1) (Nat.sub a 2)) 2

theorem countF_eq (a B J k : ℕ) : countF a B J k = SpreadGain.count a B J k := by
  unfold countF SpreadGain.count; simp only [Nat.add_eq, nat_div_eq, mn_eq]
theorem fullF_eq (a B J m : ℕ) : fullF a B J m = SpreadGain.full a B J m := by
  unfold fullF SpreadGain.full; simp only [Nat.sub_eq, nat_div_eq, mn_eq]
theorem pivotF_eq (a B J m : ℕ) : pivotF a B J m = SpreadGain.pivot a B J m := by
  unfold pivotF SpreadGain.pivot; simp only [cond_ble, Nat.add_eq, Nat.sub_eq, nat_div_eq, mn_eq]
theorem lossF_eq (a : ℕ) : lossF a = SpreadGain.loss a := by
  unfold lossF SpreadGain.loss; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]

def lowerF (B J a n k : ℕ) : ℕ :=
  cond (Nat.beq a 1) (minSumF (Nat.add B 1) 1 (Nat.mul n k) n (countF a B J k))
    (Nat.sub
      (Nat.add (minSumF (Nat.add (Nat.add B (Nat.mul (Nat.sub a 1) J)) 1) (Nat.sub (Nat.mul 2 a) 1) (Nat.mul n k) n
          (pivotF a B J (countF a B J k)))
        (Nat.sub (minSumF (Nat.add (Nat.mul a (Nat.sub B (Nat.mul a (pivotF a B J (countF a B J k))))) 1) (Nat.mul a a)
            (Nat.mul n (Nat.sub k (pivotF a B J (countF a B J k)))) n
            (Nat.sub (countF a B J k) (pivotF a B J (countF a B J k))))
          (Nat.mul (Nat.sub (countF a B J k) (pivotF a B J (countF a B J k))) (lossF a))))
      (Nat.mul (Nat.sub (pivotF a B J (countF a B J k)) (fullF a B J (countF a B J k))) (lossF a)))

theorem lowerF_eq (B J a n k : ℕ) : lowerF B J a n k = SpreadGain.lower B J a n k := by
  unfold lowerF SpreadGain.lower
  simp only [cond_beq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, minSumF_eq, countF_eq, pivotF_eq, fullF_eq, lossF_eq]

def sizeF (B J : ℕ) : ℕ :=
  Nat.sub (Nat.mul (Nat.add (mn B J) 1) (Nat.add B 1)) (Nat.div (Nat.mul (mn B J) (Nat.add (mn B J) 1)) 2)

theorem sizeF_eq (B J : ℕ) : sizeF B J = SpreadWindow.size B J := by
  unfold sizeF SpreadWindow.size
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq]

def boundaryF (B J step W : ℕ) : ℕ :=
  Nat.add (sizeF (mn B (Nat.div W step)) J)
    (cond (Nat.blt (mn B (Nat.div W step)) B)
      (Nat.sub (Nat.add (mn J (Nat.add (mn B (Nat.div W step)) 1)) 1)
        (Nat.sub (Nat.mul (Nat.add (mn B (Nat.div W step)) 1) step) W)) 0)

theorem boundaryF_eq (B J step W : ℕ) : boundaryF B J step W = SpreadWindow.boundary B J step W := by
  unfold boundaryF SpreadWindow.boundary
  simp only [cond_blt, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq, sizeF_eq]

def lexF (B J e k : ℕ) : ℕ :=
  Nat.sub (sizeF B J) (minSumF (Nat.add B 1) 1 (Nat.mul k e) e (mn k (mn (Nat.add J 1) (Nat.add B 1))))

theorem lexF_eq (B J e k : ℕ) : lexF B J e k = SpreadWindow.lex B J e k := by
  unfold lexF SpreadWindow.lex
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mn_eq, minSumF_eq, sizeF_eq]

def upF (N h k : ℕ) : ℕ := Nat.sub (Nat.sub N (Nat.mul (Nat.mul 2 h) (Nat.sub k 1))) 1

def costF (m B J A e a n lo hi k : ℕ) : ℕ :=
  mn (lexF (mn B (Nat.div (Nat.add (upF (Nat.mul m A) hi k) J) (Nat.sub 131071 hi))) J e k)
    (Nat.sub (boundaryF B J (Nat.sub 131071 hi) (upF (Nat.mul m A) hi k))
      (lowerF (mn B (Nat.div (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) k)) (Nat.sub 131071 lo))) J a n k))

theorem costF_eq (s : K1_14.Shape) (A e a n lo hi k : ℕ) :
    costF s.m s.B s.J A e a n lo hi k = SpreadInterval.cost s A e a n lo hi k := by
  unfold costF SpreadInterval.cost SpreadInterval.upperBox SpreadInterval.lowerBox SpreadInterval.upperCut upF
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq, lexF_eq, boundaryF_eq, lowerF_eq,
    SpreadInterval.D]

def costSumF (m B J A e a n lo hi : ℕ) : ℕ :=
  lp (fun r => costF m B J A e a n lo hi (Nat.add r 1)) (Nat.add (Nat.add J (Nat.div B e)) 1)

theorem costSumF_eq (s : K1_14.Shape) (A e a n lo hi : ℕ) :
    costSumF s.m s.B s.J A e a n lo hi = SpreadInterval.costSum s A e a n lo hi := by
  unfold costSumF SpreadInterval.costSum SpreadInterval.maxOrder
  have := Research6969.PhysicalWindow.Fast.rec_eq (fun r => costF s.m s.B s.J A e a n lo hi (Nat.add r 1))
    (fun r => SpreadInterval.cost s A e a n lo hi (r+1)) (fun k => costF_eq s A e a n lo hi (k+1))
    (s.J + s.B / e + 1)
  exact this

theorem costSum_le_of_fast {s : K1_14.Shape} {A e a n lo hi N : ℕ}
    (h : Nat.ble (costSumF s.m s.B s.J A e a n lo hi) N = true) :
    SpreadInterval.costSum s A e a n lo hi ≤ N := by
  rw [← costSumF_eq]; exact Nat.ble_eq.mp h

end ZSpreadFast

end ZMerged_Z6969SpreadFast

section ZMerged_Z6969Pack0589
set_option Elab.async false

-- merged module Z6969Pack0588
section Merged_Z6969Pack0588

-- Source: Research6969.GraphIntersection
section Z6969Source0656
set_option autoImplicit true
namespace Research6969.GraphIntersection
open _root_.Research6969
noncomputable section
open Polynomial
open K1_14 (FX Seeds Equation)
open K1_14_3 (SeedField)
open _root_.Research6966 B2351.Research6966
open NativeGraphExceptional (den rhs)
open PadeNativeQuotient (Native)
open NonlinearMarkDegrees (cap)

/-- Common solutions of two slope-linear equations lie on this ordinate equation. -/
def determinant {g h:Pade.Row SeedField} (a:Native g) (b:Native h) : Equation :=
  den a*rhs b-den b*rhs a

theorem vanishes {g h:Pade.Row SeedField} (a:Native g) (b:Native h)
    {K:Type*} [Field K] (ev:Equation→+*K) (velocity:K)
    (left:ev (den a)*velocity=ev (rhs a)) (right:ev (den b)*velocity=ev (rhs b)) :
    ev (determinant a b)=0 := by
  rw [determinant,map_sub,map_mul,map_mul,←left,←right]
  ring

/-- When the determinant is identically zero, a regular mark on the second
graph satisfies the original helper, even if its first denominator vanishes. -/
theorem propagates {g h:Pade.Row SeedField} (a:Native g) (b:Native h)
    (same:determinant a b=0) {K:Type*} [Field K] (ev:Equation→+*K) (v:K)
    (regular:ev (den b)≠0) (law:ev (den b)*v=ev (rhs b)) :
    ev (den a)*v=ev (rhs a) := by
  have id:=congrArg ev same
  rw [determinant,map_sub,map_zero,sub_eq_zero,map_mul,map_mul,←law] at id
  apply mul_left_cancel₀ regular
  calc ev (den b)*(ev (den a)*v)=ev (den a)*(ev (den b)*v) := by ring
    _ = _ := id

private theorem product_cap {w:Fin 2→ℕ} {v u:ℕ} {A B:Equation}
    (a:cap w v A) (b:cap w u B):cap w (v+u) (A*B) := by
  intro i
  rw [coeff_mul]
  exact Submodule.sum_mem _ (fun ij _=>MvPolynomial.mul_mem_restrictWeightAtMost (a ij.1) (b ij.2))

theorem bounds {g h:Pade.Row SeedField} (a:Native g) (b:Native h)
    (ga:g.primitive) (hb:h.primitive) (gp:0<g.graphDegree) (hp:0<h.graphDegree)
    (w:Fin 2→ℕ) (u v:ℕ) (aD:cap w u (den a)) (aB:cap w u (rhs a))
    (bD:cap w v (den b)) (bB:cap w v (rhs b)) :
    (determinant a b).natDegree≤g.graphDegree+h.graphDegree-1 ∧
      cap w (u+v) (determinant a b) := by
  obtain ⟨d₁,y₁⟩:=NativeGraphMarks.equation_degrees a ga
  obtain ⟨d₂,y₂⟩:=NativeGraphMarks.equation_degrees b hb
  change (den a).natDegree≤_ at d₁
  change (den b).natDegree≤_ at d₂
  change (rhs a).natDegree≤_ at y₁
  change (rhs b).natDegree≤_ at y₂
  constructor
  · apply (natDegree_sub_le ..).trans (max_le _ _)
    · exact (natDegree_mul_le.trans (Nat.add_le_add d₁ y₂)).trans (by omega)
    · exact (natDegree_mul_le.trans (Nat.add_le_add d₂ y₁)).trans (by omega)
  · intro i
    rw [determinant,coeff_sub]
    exact Submodule.sub_mem _ (product_cap aD bB i) (Nat.add_comm v u ▸ product_cap bD aB i)

end
end Research6969.GraphIntersection
end Z6969Source0656

-- Source: Research6969.HelperGraph
section Z6969Source0657
set_option autoImplicit true
namespace Research6969.HelperGraph
open _root_.Research6969
noncomputable section
open K1_14 (Seeds Jet Equation)
open K1_14_1_4 (doubleMap)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open K1_14_3 (SeedField SeedClosure fibreRow)
open _root_.Research6966 B2351.Research6966
open NativeGraphExceptional (den rhs)
open PadeNativeQuotient (Native)
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

/-- Every actual slope-one prime in the helper prefix has a native model
for its own rational graph, including nonlinear ordinate dependence. -/
theorem of_prime {H:Jet} (prime:Prime H) (slope:H.natDegree=1) :
    ∃ (G:Pade.Row SeedField) (N:Native G),G.primitive ∧ N.poly=H ∧ G.graphDegree=jetDegree H := by
  let N:=PhysicalHelperTariff.realization prime slope
  have gp:=(PhysicalHelperTariff.primitive prime slope)
  exact ⟨PhysicalHelperTariff.graphOf H,N,gp,rfl,(HelperWeightCap.native_degree N gp).symm⟩

/-- A zero graph determinant identifies both primitive integer representatives
up to a unit, and therefore identifies the two measured native degrees. -/
theorem associated_of_zero {G H:Pade.Row SeedField} (A:Native G) (B:Native H)
    (ga:G.primitive) (hb:H.primitive) (zero:GraphIntersection.determinant A B=0):
    Associated A.poly B.poly := by
  classical
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  letI : UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have equal:den A*rhs B=den B*rhs A:=sub_eq_zero.mp zero
  have cross:C (den B)*A.poly=C (den A)*B.poly:=by
    rw [←NativeProjectedWitness.graph_eq A ga,←NativeProjectedWitness.graph_eq B hb]
    have same:=congrArg (fun x:Equation=>C x:Equation→Jet) equal
    simp only [map_mul] at same
    linear_combination same
  have ir:=NativeWitnessBank.irreducible A ga
  have mult:A.poly∣C (den A)*B.poly:=cross ▸ dvd_mul_left A.poly _
  have d:A.poly∣B.poly:=ir.prime.dvd_or_dvd mult |>.resolve_left (by
    intro dv
    have le:=natDegree_le_of_dvd dv (C_ne_zero.mpr (NativeGraphExceptional.den_ne A ga))
    rw [NativeGraphMarks.slope_degree A ga,natDegree_C] at le
    omega)
  exact ir.associated_of_dvd (NativeWitnessBank.irreducible B hb) d

theorem same_degrees {G H:Pade.Row SeedField} (A:Native G) (B:Native H)
    (ga:G.primitive) (hb:H.primitive) (zero:GraphIntersection.determinant A B=0):
    G.graphDegree=H.graphDegree ∧ seedDegree A.poly=seedDegree B.poly := by
  have assoc:=associated_of_zero A B ga hb zero
  have mono {x y:Jet} (nz:y≠0) (div:x∣y):jetDegree x≤jetDegree y ∧ seedDegree x≤seedDegree y:=by
    obtain ⟨z,eq⟩:=div
    have ne:x*z≠0:=eq ▸ nz
    rw [eq,jetDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
      seedDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
    omega
  obtain ⟨y1,z1⟩:=mono B.primitive.ne_zero assoc.dvd
  obtain ⟨y2,z2⟩:=mono A.primitive.ne_zero assoc.symm.dvd
  rw [←HelperWeightCap.native_degree A ga,←HelperWeightCap.native_degree B hb]
  exact ⟨Nat.le_antisymm y1 y2,Nat.le_antisymm z1 z2⟩


theorem same_mark {G H:Pade.Row SeedField} (A:Native G) (B:Native H) (ga:G.primitive)
    (hb:H.primitive) (zero:GraphIntersection.determinant A B=0)
    {F:Type*} [Field F] (eval:Jet→+*F) : eval A.poly=0 ↔ eval B.poly=0 := by
  have same:=associated_of_zero A B ga hb zero
  constructor
  · intro h
    exact zero_dvd_iff.mp (h ▸ _root_.map_dvd eval same.dvd)
  · intro h
    exact zero_dvd_iff.mp (h ▸ _root_.map_dvd eval same.symm.dvd)

end
end Research6969.HelperGraph
end Z6969Source0657

-- Source: Research6969.JointClosure
section Z6969Source0658
set_option autoImplicit true
namespace Research6969.JointClosure
open _root_.Research6969
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation FX Jet Seeds graphEval atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open JointLedger (Book Pass)
open JointRouted (seedWeight ordWeight)
open scoped Classical Differential
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem bounded {u del} {M:P1.ModelAt 33911 u del} {Γ:Finset K} (F:P1.FamilyAt 179662 M Γ)
    (hi:M.overhead.toNat≤2733) (paid:Finset K) (A B:Finset Surface) (mainGeo:∀q∈A,Parent q) (rescueGeo:∀q∈B,Parent q)
    (mainSources rescueSources:Finset (Ideal Ambient)) (ma:∀Q∈mainSources,Active Q) (ra:∀Q∈rescueSources,Active Q)
    (mo:∀q∈A,∃Q∈mainSources,q.asIdeal=Q.comap toJet) (ro:∀q∈B,∃Q∈rescueSources,q.asIdeal=Q.comap toJet)
    (m r:Book) (wm wr:Fin 4→ℕ) (m0:m.ordinateCredit=wm 0) (m12:m.seedCredit=wm 1+wm 2)
    (r0:r.ordinateCredit=wr 0) (r12:r.seedCredit=wr 1+wr 2)
    (paidCap:paid.card+(∑k,wm k*mass mainSources k)+(∑k,wr k*mass rescueSources k)≤m.fee+r.fee)
    (sizeM:mass mainSources 1≤m.seedMass) (sizeR:mass rescueSources 1≤r.seedMass)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U limit:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179662) (tame:degree<p) (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (cover:∀ z∈Γ,z∈paid ∨ (∃q∈A,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) ∨
      ((evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
       evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 ∧
       ∃q∈B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0))
    {maxDegree:ℕ} (allowed:maxDegree<64) {h:Equation} (union:JointProjection.Product (A∪B) h) (grade:h.natDegree≤maxDegree)
    (guardM:(2*maxDegree-1)*m.seedMass<p) (guardR:(2*maxDegree-1)*r.seedMass<p)
    (table:∀ i j:Fin (maxDegree+1),i.val+j.val≤maxDegree→Pass m r (seedWeight degree U)
      (ordWeight degree (G.graphDegree-1)) limit i.val j.val) : Γ.card≤limit := by
  classical
  obtain ⟨f,main⟩:=JointProjection.exists_product A mainGeo
  obtain ⟨g,rescue⟩:=JointProjection.exists_product B rescueGeo
  let S:=Γ\paid
  have sub:S⊆Γ:=sdiff_subset
  have mainSeed:=((JointProjection.measures main mainSources ma mo).2).trans sizeM
  have rescueSeed:=((JointProjection.measures rescue rescueSources ra ro).2).trans sizeR
  have details z (hz:z∈S) (miss:jetAt (C f) (M.label z) (F.scalar z)≠0) :
      (evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
        evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 := by
    rcases (cover z (sub hz)).resolve_left (mem_sdiff.mp hz).2 with ⟨q,hq,mark⟩ | ⟨law,reg,_⟩
    · exact (miss (mark _ (main.vanishes hq))).elim
    · exact ⟨law,reg⟩
  have owners z (hz:z∈S) : ∃q∈A∪B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0:=by
    rcases (cover z (sub hz)).resolve_left (mem_sdiff.mp hz).2 with ⟨q,hq,mark⟩|⟨_,_,q,hq,mark⟩
    · exact ⟨q,mem_union_left _ hq,mark⟩
    · exact ⟨q,mem_union_right _ hq,mark⟩
  have coef:2*h.natDegree-1≤2*maxDegree-1:=by omega
  obtain ⟨j,w,sum,jcap,wcap,count⟩:=JointRouted.invoice_optional F sub hi main rescue union N gp nonlinear pos dp phys
    gap tame width (by omega) ((Nat.mul_le_mul coef mainSeed).trans_lt guardM)
    ((Nat.mul_le_mul coef rescueSeed).trans_lt guardR) owners
    (fun z hz miss=>(details z hz miss).1) (fun z hz miss=>(details z hz miss).2)
  have cm:=JointProjection.credit main mainSources ma mo wm (e:=f.natDegree) (v:=K1_14_4.seedDegree f) le_rfl le_rfl
  have cr:=JointProjection.credit rescue rescueSources ra ro wr jcap wcap
  rw [←m0,←m12] at cm
  rw [←r0,←r12] at cr
  have fair:=table ⟨f.natDegree,by omega⟩ ⟨j,by omega⟩ (by simpa using sum.trans_le grade)
  apply JointLedger.consume m r (i:=f.natDegree) (j:=j) (v:=K1_14_4.seedDegree f) (w:=w) (paid:=paid.card)
    (surviving:=S.card) card_le_card_sdiff_add_card _ count mainSeed (wcap.trans rescueSeed) fair
  omega

theorem small {u del} {M:P1.ModelAt 33911 u del} {Γ:Finset K} (F:P1.FamilyAt 179662 M Γ)
    (hi:M.overhead.toNat≤2733) (paid:Finset K) (A B:Finset Surface) (mainGeo:∀q∈A,Parent q) (rescueGeo:∀q∈B,Parent q)
    (mainSources rescueSources:Finset (Ideal Ambient)) (ma:∀Q∈mainSources,Active Q) (ra:∀Q∈rescueSources,Active Q)
    (mo:∀q∈A,∃Q∈mainSources,q.asIdeal=Q.comap toJet) (ro:∀q∈B,∃Q∈rescueSources,q.asIdeal=Q.comap toJet)
    (m r:Book) (wm wr:Fin 4→ℕ) (m0:m.ordinateCredit=wm 0) (m12:m.seedCredit=wm 1+wm 2)
    (r0:r.ordinateCredit=wr 0) (r12:r.seedCredit=wr 1+wr 2)
    (paidCap:paid.card+(∑k,wm k*mass mainSources k)+(∑k,wr k*mass rescueSources k)≤m.fee+r.fee)
    (sizeM:mass mainSources 1≤m.seedMass) (sizeR:mass rescueSources 1≤r.seedMass)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U limit:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179662) (tame:degree<p) (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (cover:∀ z∈Γ,z∈paid ∨ (∃q∈A,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) ∨
      ((evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
       evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 ∧
       ∃q∈B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0))
    {h:Equation} (union:JointProjection.Product (A∪B) h) (grade:h.natDegree≤21)
    (guardM:41*m.seedMass<p) (guardR:41*r.seedMass<p)
    (table:∀ i j:Fin 22,i.val+j.val≤21→Pass m r (seedWeight degree U)
      (ordWeight degree (G.graphDegree-1)) limit i.val j.val) : Γ.card≤limit :=
  bounded F hi paid A B mainGeo rescueGeo mainSources rescueSources ma ra mo ro m r wm wr m0 m12 r0 r12 paidCap
    sizeM sizeR N gp nonlinear pos dp phys gap tame width cover (maxDegree:=21) (by decide)
    union grade guardM guardR table


end
end Research6969.JointClosure
end Z6969Source0658

-- Source: Research6969.PrefixEarlySettlement
section Z6969Source0659
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969Early
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family OnSurface)
open Prefix6969Rescue (graphShape regular)
open _root_.Research6969 B2351.Research6969 _root_.Research6966 B2351.Research6966
open scoped Classical Differential BigOperators

theorem compensate (w c n v : ℕ) (cap : n ≤ v) :
    w*n ≤ c*n+(w-c)*v := by
  have le : w ≤ c+(w-c) := by omega
  exact (Nat.mul_le_mul_right n le).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)

theorem graph_exit {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) {G : Jet} (prime : Prime G) (slope : G.natDegree=1)
    {a U d : ℕ} (low : 2≤K1_14_2_2_2_1.jetDegree G) (hp : 0<U) (caps : RowCaps G (graphShape a U))
    (physical : 131071+M.overhead≤(d:ℤ)) (dp : 0<d) (gap : d<179662) (tame : d<p)
    {S : Finset Surface} (geo : ∀q∈S,Parent q)
    (src : Finset (Ideal Ambient)) (active : ∀J∈src,Active J)
    (origin : ∀q∈S,∃J∈src,q.asIdeal=J.comap toJet)
    (on : ∀γ∈T,∃q∈S,OnSurface F q γ)
    (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0)
    (reg : ∀γ∈T,regular G (M.label γ) (F.scalar γ))
    (credit : Fin 4→ℕ) {e v : ℕ} (ec : mass src 0 ≤ e) (vc : mass src 1 ≤ v) :
    T.card ≤ (∑k,credit k*mass src k)+
      (JointRouted.seedWeight d U^2-credit 0)*e+
      (2*JointRouted.seedWeight d U*JointRouted.ordWeight d (a-1)-credit 1)*v := by
  obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
  have hg : K1_14_2_2_2_1.jetDegree G ≤ a :=
    (K1_14_2_2_2_1.jetDegree_le G a).mpr fun j i hn => (caps j i hn).1
  have nonlinear : 2≤H.graphDegree := degree.symm ▸ low
  obtain ⟨f,proj⟩ := JointProjection.exists_product S geo
  have measures := JointProjection.measures proj src active origin
  have width (j i : ℕ) : ((N.poly.coeff j).coeff i).totalDegree≤U := by
    rw [eq]
    by_cases hz : (G.coeff j).coeff i = 0
    · simp [hz]
    · exact (caps j i hz).2.2
  have fit : 179662≤Fintype.card I := by
    rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]
    decide
  have counted := NativeSurfaceCount.regular_equation F sub proj.primitive.ne_zero
    N gp nonlinear hp width ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) physical dp gap fit tame
    (fun γ mem => by simpa only [NativeGraphExceptional.den,NativeGraphExceptional.rhs,eq] using
      Prefix6969Rescue.graph_law slope (roots γ mem))
    (fun γ mem => by
      obtain ⟨q,hq,mark⟩ := on γ mem
      have hit := mark _ (proj.vanishes hq)
      simpa [jetAt,NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval] using hit)
    (fun γ mem => by simpa only [NativeGraphExceptional.den,eq,regular,Prefix6969Rescue.denominator,
      NativeLostCurve.seed,NativeSurfaceCount.label] using reg γ mem)
  have rounded := NativeSurfaceCount.round_price (bad:=0) (marks:=T.card) (g:=f.natDegree)
    (v:=K1_14_4.seedDegree f) (r:=H.graphDegree-1) (u:=U) (n:=Fintype.card I)
    (a:=179662) (d:=d) (by simpa using counted)
  simp only [Nat.zero_add] at rounded
  change T.card≤f.natDegree*JointRouted.seedWeight d U^2+
    2*K1_14_4.seedDegree f*JointRouted.seedWeight d U*JointRouted.ordWeight d (H.graphDegree-1) at rounded
  have ord : JointRouted.ordWeight d (H.graphDegree-1) ≤ JointRouted.ordWeight d (a-1) := by
    apply Nat.add_le_add_right
    apply Int.toNat_le_toNat
    apply Int.ceil_mono
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.sub_le_sub_right (degree.trans_le hg) 1
    · unfold MarkedAdaptive.price
      positivity
  have payE := compensate (JointRouted.seedWeight d U^2) (credit 0) (mass src 0) e ec
  have payV := compensate (2*JointRouted.seedWeight d U*JointRouted.ordWeight d (a-1))
    (credit 1) (mass src 1) v vc
  have nd := rounded.trans (Nat.add_le_add (Nat.mul_le_mul_right _ measures.1)
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 measures.2)) ord))
  rw [show mass src 0 * JointRouted.seedWeight d U ^ 2 =
    JointRouted.seedWeight d U ^ 2 * mass src 0 by ring,
    show 2 * mass src 1 * JointRouted.seedWeight d U * JointRouted.ordWeight d (a-1) =
    (2*JointRouted.seedWeight d U*JointRouted.ordWeight d (a-1))*mass src 1 by ring] at nd
  simp only [Fin.sum_univ_four]
  omega

theorem coefficient_mono : Monotone JointLedger.coefficient := by
  intro j k le
  unfold JointLedger.coefficient
  apply Nat.mul_le_mul_right
  apply Nat.sub_le_sub_right
  exact Nat.add_le_add (B2351.Research6969.Near6969FactorPrice.rate_mono (max_le_max le_rfl le))
    (Nat.mul_le_mul_left _ le)

theorem marked_exit {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2733)
    {S : Finset Surface} (geo : ∀q∈S,Parent q)
    (src : Finset (Ideal Ambient)) (active : ∀J∈src,Active J)
    (origin : ∀q∈S,∃J∈src,q.asIdeal=J.comap toJet)
    (on : ∀γ∈T,∃q∈S,OnSurface F q γ)
    (credit : Fin 4→ℕ) {e v : ℕ} (ec : mass src 0 ≤ e) (vc : mass src 1 ≤ v)
    (small : e<64) (char : (2*e-1)*v<p) :
    T.card ≤ (∑k,credit k*mass src k)+
      (JointLedger.coefficient e-credit 1)*v+2*e^2 := by
  obtain ⟨f,proj⟩ := JointProjection.exists_product S geo
  have measures := JointProjection.measures proj src active origin
  have deg := measures.1.trans ec
  have actual := JointMarked.owned_count F sub hi f proj.primitive proj.separable
    (deg.trans_lt small) measures.2
    ((Nat.mul_le_mul
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 deg) 1) vc).trans_lt char) (by
      intro γ mem
      obtain ⟨q,hq,mark⟩ := on γ mem
      simpa [jetAt,Polynomial.eval_map] using mark _ (proj.vanishes hq))
  by_cases z : f.natDegree=0
  · simp only [z, JointMarked.price, if_true] at actual
    exact actual.trans (Nat.zero_le _)
  rw [JointMarked.price, if_neg z] at actual
  have lin : (B2351.Research6969.Near6969FactorPrice.rate (max 3 f.natDegree)+2*f.natDegree-1)*
      (p*mass src 1) ≤ JointLedger.coefficient e * mass src 1 := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (coefficient_mono deg) le_rfl
  have curve : (max 3 f.natDegree-1)*f.natDegree ≤ 2*e^2 := by
    have ep : 1≤e := (Nat.pos_of_ne_zero z).trans_le deg
    have b : max 3 f.natDegree-1 ≤ 2*e := by
      have h : max 3 f.natDegree ≤ 2*e+1 := max_le (by omega) (by omega)
      omega
    simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul b deg
  have pay := compensate (JointLedger.coefficient e) (credit 1) (mass src 1) v vc
  simp only [Fin.sum_univ_four]
  omega

end
end Lower6960.Prefix6969Early
end Z6969Source0659

-- Source: Research6969.SpreadMoment
section Z6969Source0660
set_option autoImplicit true
namespace Research6969.SpreadMomentProof
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment4184_900 : P1_7_1.groupedPoleMoment 4184 900 ≤ 8370437628682 :=
  _root_.B2351.ZPoleFast.certified_of_fast 4184 900 8370437628682 (by decide) (by decide +kernel)

end Research6969.SpreadMomentProof
end Z6969Source0660

-- Source: Research6969.SpreadRanks
section Z6969Source0661
set_option autoImplicit true
namespace Research6969.SpreadCatalogue
open _root_.Research6969
open _root_.Research6966 B2351.Research6966
open K1_14 (Shape)
def shape : Shape := ⟨3000, 4184, 900, 530820⟩
def box : Fin 2 → ℕ := ![265410, 265410]
def nodes : ℕ := 808165480857600
def moment : ℕ := 8370437628682

theorem node_eq : P1_7_1.nodeRows shape = nodes := by
  have rank := P1_7_1_2.six_nodeRows shape (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (shape.m-2*shape.J) shape.J = 6*nodes := by decide
  rw [closed] at rank
  omega

theorem pole_cap : P1_7_1.groupedPoleMoment shape.B shape.J ≤ moment :=
  Research6969.SpreadMomentProof.moment4184_900

end Research6969.SpreadCatalogue
end Z6969Source0661


end Merged_Z6969Pack0588

-- merged module Z6969Pack0589
section Merged_Z6969Pack0589


-- Source: Research6969.PrefixEarlyPacket
section Z6969Source0676
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969Early
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family OnSurface word)
open Prefix6969Main (Pricing Band)
open Prefix6969Rescue (EarlyPrice graphShape)
open _root_.Research6969 B2351.Research6969 _root_.Research6966 B2351.Research6966
open scoped Classical BigOperators

/-- Terminal input for an early event's own invoice. The main book keeps
the whole projected degree and both available seed-credit columns. -/
structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (fee ord seed e v : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q∈parents,Parent q
  terminal : ∀ q∈parents,TerminalBanks.Pass Crt (word M) 179662 Research6969.SpreadCatalogue.shape q
  degree_cap : projected.natDegree ≤ e
  seed_cap : K1_14_4.seedDegree projected ≤ v
  bill : paid.card+ord*projected.natDegree+seed*K1_14_4.seedDegree projected≤fee
  cover : ∀ z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

structure Exit where
  mDegree : ℕ
  mWidth : ℕ
  rDegree : ℕ
  rWidth : ℕ
  marked : Bool

def Exit.extra (x : Exit) (band : Band) (rp : EarlyPrice) : ℕ :=
  let d := 131071+band.last
  if x.marked then
    (JointLedger.coefficient x.rDegree-rp.credit 1)*x.rWidth+2*x.rDegree^2
  else
    (JointRouted.seedWeight d rp.seed^2-rp.credit 0)*x.rDegree+
    (2*JointRouted.seedWeight d rp.seed*JointRouted.ordWeight d (rp.degree-1)-rp.credit 1)*x.rWidth

structure Exit.Valid (x : Exit) (main : Prefix6969Main.Plan)
    (rescue : Prefix6969Rescue.Plan) (rp : EarlyPrice) : Prop where
  mDegree : main.history main.last 0 < (x.mDegree : ℚ)+1
  mWidth : main.history main.last 1 < (x.mWidth : ℚ)+1
  rDegree : rescue.history rp.stop 0 < (x.rDegree : ℚ)+1
  rWidth : rescue.history rp.stop 1 < (x.rWidth : ℚ)+1
  tame : x.marked=true → x.rDegree<64 ∧ (2*x.rDegree-1)*x.rWidth<p

theorem settle {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : Prefix6969Main.Plan} {mp : Pricing} {band : Band}
    (mainValid : main.Valid) (mainPrice : mp.Valid main band)
    {first extra a low floor : ℕ} {outer : P1_7.Bank}
    (mainSource : main.Sources first band.last outer extra a low floor)
    {rescue : Prefix6969Rescue.Plan} {rp : EarlyPrice}
    (rescueSource : rescue.Sources first band.last) (rescuePrice : rp.Valid rescue band)
    (x : Exit) (checks : x.Valid main rescue rp) (firstPositive : 0<first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : PrefixRows.Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179662 M.overhead.toNat 10-1)) G)
    (nonlinear : 2 ≤ jetDegree G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Packet F Crt (mp.fee+rp.fee+x.extra band rp) (mp.retainedCredit 0)
      (mp.retainedCredit 1+mp.retainedCredit 2) x.mDegree x.mWidth) := by
  obtain ⟨R,J,Q,B,paid,A,S,_,pay,ms,rs,mg,mo,rg,covered⟩ :=
    Prefix6969Pair.produce F Crt mainValid mainPrice mainSource rescueSource rescuePrice firstPositive
      lo hi noPole residues phys prime slope seeded caps known mainDegree mainSeed mainFloor
      rescueDegree rescueSeed rescueFloor
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  have ra (P) (mem : P∈B.final) : Active P :=
    (Q.parent_geom (Prefix6969Rescue.Invoice.Book.final_initial B mem)).1
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0 ∧
    Prefix6969Rescue.regular G (M.label γ) (F.scalar γ) ∧ ∃q∈S,OnSurface F q γ)
  have tr : T⊆Γ := filter_subset _ _
  have rgeo : ∀ q∈S,Parent q := fun q h => (rg q h).1
  have rorigin : ∀ q∈S,∃P∈B.final,q.asIdeal=P.comap toJet := fun q h => (rg q h).2.2
  have ton : ∀γ∈T,∃q∈S,OnSurface F q γ := fun _ h => (mem_filter.mp h).2.2.2
  have rd := cap_nat (rs 0) checks.rDegree
  have rw := cap_nat (rs 1) checks.rWidth
  have hiAll : M.overhead.toNat≤2733 := hi.trans (by cases band <;> decide)
  have exit : T.card ≤ Prefix6969Rescue.Invoice.charge B rp.credit+x.extra band rp := by
    cases hm : x.marked
    · have cc : RowCaps G (graphShape rp.degree rp.seed) := rescuePrice.graph_shape ▸ caps
      have ph : 131071+M.overhead≤((131071+band.last:ℕ):ℤ) := by
        push_cast
        omega
      simpa only [Exit.extra,hm,Bool.false_eq_true,ite_false,Prefix6969Rescue.Invoice.charge,add_assoc] using
        graph_exit F tr prime slope nonlinear rescuePrice.seed_pos cc ph
          (by cases band <;> decide) (by cases band <;> decide) (by cases band <;> decide)
          rgeo B.final ra rorigin ton
          (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2.1) rp.credit rd rw
    · obtain ⟨small,char⟩ := checks.tame hm
      simpa only [Exit.extra,hm,ite_true,Prefix6969Rescue.Invoice.charge,add_assoc] using
        marked_exit F tr hiAll rgeo B.final ra rorigin ton rp.credit rd rw small char
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have credit := JointProjection.credit project J.final ma mo mp.retainedCredit
    (e:=f.natDegree) (v:=K1_14_4.seedDegree f) le_rfl le_rfl
  change _ ≤ mp.charge J.final at credit
  refine ⟨⟨paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    measures.1.trans (cap_nat (ms 0) checks.mDegree),
    measures.2.trans (cap_nat (ms 1) checks.mWidth),?_,?_⟩⟩
  · have union := card_union_le paid T
    omega
  · intro γ mem
    rcases covered γ mem with taken|⟨_,q,hq,on⟩|resc
    · exact Or.inl (mem_union_left _ taken)
    · exact Or.inr ⟨q,hq,on⟩
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,resc⟩))

end
end Lower6960.Prefix6969Early
end Z6969Source0676

-- Source: Research6969.PrefixNearOuter
section Z6969Source0677
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.Prefix6969NearOuter
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open _root_.Research6966 B2351.Research6966

/-- Split using the actual outer prefix, and derive the native physical
baseline of every nontrivial exception at the near endpoint. -/
theorem split {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2490 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2587)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ R : Prefix6969Wide.Rows F Crt, R.out.exception = 1 ∨
      ∃ phys : HelperPhysicalModel.Model Crt R.out.exception,
        PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
          (Prefix6969Helper.helperCutoff M.overhead.toNat)) R.out.exception ∧
        R.out.exception.natDegree = 1 ∧
        1 ≤ jetDegree R.out.exception ∧ jetDegree R.out.exception ≤ 7 ∧
        1 ≤ seedDegree R.out.exception ∧ seedDegree R.out.exception ≤ 61 ∧
        (2 ≤ jetDegree R.out.exception → seedDegree R.out.exception ≤ 56) ∧
        jetDegree R.out.exception * 128484 - 1 ≤ RawPhysicalDegree.weight
          (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
  obtain ⟨R⟩ := Prefix6969Wide.rows F Crt lo hi noPole residues
  refine ⟨R, ?_⟩
  rcases R.out.kind with unit | common
  · exact Or.inl unit
  have hiAll : M.overhead.toNat ≤ 33911 := hi.trans (by decide)
  obtain ⟨line, jd, jmax, sd, smax, nonlinear⟩ :=
    Prefix6969Helper.helper_common_caps Crt (word M) lo hiAll
      common.1 common.2.2.1 common.2.1 common.2.2.2
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model Crt common.1 common.2.1
  have hraw : 0 < 131071-M.overhead.toNat := by omega
  have lower := HelperWeightCap.weight_lower phys common.1.ne_zero _ hraw
  have endpoint : 128484 ≤ 131071-M.overhead.toNat := by omega
  have m := Nat.mul_le_mul_left (jetDegree R.out.exception) endpoint
  rw [Nat.mul_comm (jetDegree R.out.exception) (131071-M.overhead.toNat)] at m
  rw [line] at lower
  exact Or.inr ⟨phys, common, line, jd, jmax, sd, smax, nonlinear, by omega⟩

end
end Lower6960.Prefix6969NearOuter
end Z6969Source0677

-- Source: Research6969.PrefixNearOrdinary
section Z6969Source0678
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969NearOuter
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (toJet)
open K1_14_2_2 (Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family OnSurface word)
open _root_.Research6969 B2351.Research6969 _root_.Research6966 B2351.Research6966
open scoped Classical BigOperators Differential

abbrev affineFee : ℕ :=
  p*61+(3*(133658*61)^2*(262144-133658)^3)/(179662-133658)^3

private theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2587)
    {G : Jet} (prime : Prime G) (slope : G.natDegree=1) (affine : jetDegree G=1)
    (width : seedDegree G≤61) (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0) :
    T.card≤affineFee := by
  obtain ⟨graph,N,gp,eq,deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h=>h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _=>1) 61 := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [←Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G 61).mp width j i)
  exact NativeAffineTariff.price_floor F sub N gp (deg.trans affine) 61 (by decide) cap
    (by decide) 133658 (by omega) (by decide) (by decide) (by decide) (by decide) own

/-- The refitted actual main packet transfers when the outer exception is
a unit or its affine zero marks have been paid. -/
theorem ordinary {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Prefix6969Wide.Rows F Crt)
    (hi : M.overhead.toNat≤2587)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (mode : R.out.exception=1 ∨ Prime R.out.exception ∧ R.out.exception.natDegree=1 ∧
      jetDegree R.out.exception=1 ∧ seedDegree R.out.exception≤61) :
    Nonempty (Prefix6969Early.Packet F Crt 239000000000000000 133994566145700 1590006772040 351 6143) := by
  obtain ⟨J,C,A,pay,ms,mg,mo,covered⟩:=R.main_prefix hi noPole residues
  let T := Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)=0)
  have affinePay : T.card≤affineFee := by
    rcases mode with unit | ⟨prime,slope,affine,width⟩
    · have empty : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro γ mem
        have root := (mem_filter.mp mem).2
        simpa [unit,jetAt] using root
      simp [empty]
    · exact affine_roots F (filter_subset _ _) hi prime slope affine width
        (fun _ h=>(mem_filter.mp h).2)
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md : mass J.final 0≤335 := by
    apply Nat.le_of_lt_succ
    have q := ms 0
    change (mass J.final 0:ℚ)≤459151/1369 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (459151:ℚ)/1369<336)
  have mv : mass J.final 1≤5964 := by
    apply Nat.le_of_lt_succ
    have q := ms 1
    change (mass J.final 1:ℚ)≤16330489/2738 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (16330489:ℚ)/2738<5965)
  let ordCredit : ℕ := 133994566145700
  let seedCredit : ℕ := 1590006772040
  let w := Prefix6969Wide.retainedCredit
  let adjust := (ordCredit-w 0)*335+(seedCredit-w 1)*5964
  have adj : ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f ≤
      Prefix6969Wide.retainedCharge J.final+adjust := by
    have cov0 := Prefix6969Early.compensate ordCredit (w 0) (mass J.final 0) 335 md
    have cov1 := Prefix6969Early.compensate seedCredit (w 1) (mass J.final 1) 5964 mv
    have pr0 := Nat.mul_le_mul_left ordCredit measures.1
    have pr1 := Nat.mul_le_mul_left seedCredit measures.2
    unfold Prefix6969Wide.retainedCharge adjust
    change _ ≤ (∑k,w k*mass J.final k)+_
    simp only [Fin.sum_univ_four]
    omega
  have total : Prefix6969Wide.prefixCap+adjust+affineFee≤239000000000000000 := by decide +kernel
  refine ⟨⟨C.paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    (measures.1.trans md).trans (by decide),(measures.2.trans mv).trans (by decide),?_,?_⟩⟩
  · have union := card_union_le C.paid T
    change (C.paid∪T).card+ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f≤239000000000000000
    omega
  · intro γ mem
    by_cases root : jetAt R.out.exception (M.label γ) (F.scalar γ)=0
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,root⟩))
    · rcases covered γ (mem_filter.mpr ⟨mem,root⟩) with paid | surface
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr surface

end
end Lower6960.Prefix6969NearOuter
end Z6969Source0678


end Merged_Z6969Pack0589

end ZMerged_Z6969Pack0589

end B2351
